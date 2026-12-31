import FvdepCore.Workflow.Fetch
import Tests.RecordT

/-! ## U11 F: `fvdep fetch` as a plan (scripted answers; the claims = `FetchPlanClaims`) -/

namespace FetchT

open FvdepCore FvdepCore.Lifecycle LifecycleT RecordT

def src : String := "https://example.org/lib.git"

def sid : Workflow.StoreId := ⟨src, key, "/c/library/v2/" ++ key⟩

def pin : String := toString c1

def feedBytes :
    ByteArray := match encodeLifecycle rich with
  | .ok b => b
  | .error _ => .empty

/-- A run's effects (`store`, `lock`, `read:` + the file, `feed`, `clock`, `put:` + the bytes' text,
`unlock`, `out:` / `err:` + the text) + its exit, each effect answered by `answer`
(fuel-bounded). -/
def trace (answer : Eff → Response) : Nat → Plan UInt32 → List String × Option UInt32
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let w :=
      match e with
      | .out s => ["out:" ++ s]
      | .err s => ["err:" ++ s]
      | .file _ name _ => ["read:" ++ name]
      | .workflow .store => ["store"]
      | .workflow (.storeLock _ _) => ["lock"]
      | .workflow (.storeUnlock _) => ["unlock"]
      | .workflow (.feed _ _) => ["feed"]
      | .workflow .clock => ["clock"]
      | .workflow (.recordPut _ b) => ["put:" ++ FvdepCore.Index.Command.textOfBytes b]
      | _ => []
    let (ws, r) := trace answer n (k (answer e))
    (w ++ ws, r)

/-- `fvdep fetch` over scripted answers (defaults: the store `sid`, the lock held, no record, the
head `c1` holding `rich`, the clock `t0`, the replace done). -/
def fetchRun (store : Except String Workflow.StoreId := .ok sid) (lock : Workflow.LockObs := .held)
    (rec : Project.FileObs := .absent)
    (feed : Except String (String × ByteArray) := .ok (pin, feedBytes)) (time : String := t0)
    (put : Except String Unit := .ok ()) : List String × Option UInt32 :=
  trace
    (fun
      | .workflow .store => .workflow (.store store)
      | .workflow (.storeLock _ _) => .workflow (.storeLock lock)
      | .file _ _ _ => .file rec
      | .workflow (.feed _ _) => .workflow (.feed feed)
      | .workflow .clock => .workflow (.clock time)
      | .workflow (.recordPut _ _) => .workflow (.written put)
      | .workflow (.storeUnlock _) => .workflow (.written (.ok ()))
      | _ => .done)
    20 (Workflow.Fetch.plan {})

def putText (r : Record) : String := "put:" ++ FvdepCore.Index.Command.textOfBytes (bytesOf r)

def front : List String := ["store", "lock", "read:lifecycle.json"]

def fetched (t : String) : String := "out:Fetched library status at " ++ pin ++ " (" ++ t ++ ")\n"

def cases : List (String × (Unit → Bool)) :=
  [("fetch: never fetched — the store, its lock, the record, the feed, the clock, the replace, " ++
        "the unlock, then the fetched line (F2, L4)",
      fun _ =>
      fetchRun == (front ++ ["feed", "clock", putText first, "unlock", fetched t0], some 0)),
    ("fetch: a prior record's observed notices kept, the head's added (L4)", fun _ =>
      let t1 := "2026-12-12T10:00:00Z"
      let prev := { first with observed := gone :: first.observed }
      fetchRun (rec := .bytes (bytesOf prev)) (time := t1) ==
        (front ++
            ["feed", "clock", putText (afterFetch key (some prev) rich c1 t1), "unlock",
              fetched t1],
          some 0)),
    ("fetch: a damaged record = io before any network, the lock released (L3, F2)", fun _ =>
      let dam (why : String) : List String × Option UInt32 :=
        (front ++
            ["unlock",
              "err:infra io: the library store of " ++ src ++ " is damaged: " ++ why ++ "\n"],
          some 2)
      fetchRun (rec := .nonregular .link) == dam "lifecycle.json is a link" &&
        fetchRun (rec := .bytes reordered) == dam "lifecycle.json is not in canonical form"),
    ("fetch: F1's failure + a feed outside schema 1 = Fetch failed + the last successful fetch, " ++
        "nothing written (F3)",
      fun _ =>
      fetchRun (feed := .error "x") ==
          (front ++ ["feed", "unlock", "err:Fetch failed: x. Last successful fetch: never.\n"],
            some 2) &&
        fetchRun (rec := .bytes (bytesOf first)) (feed := .error "x") ==
          (front ++
              ["feed", "unlock", "err:Fetch failed: x. Last successful fetch: " ++ t0 ++ ".\n"],
            some 2) &&
        match fetchRun (feed := .ok (pin, "{".toUTF8)) with
        | (ws, some 2) =>
          ws.take 5 == front ++ ["feed", "unlock"] && ws.length == 6 &&
            ws.any fun w =>
              w.startsWith
                ("err:Fetch failed: library commit " ++ pin ++
                  " holds a lifecycle-v1.json outside schema 1: ")
        | _ => false),
    ("fetch: a clock outside UTC = io, nothing written (F2)", fun _ =>
      fetchRun (time := "") ==
        (front ++ ["feed", "clock", "unlock", "err:infra io: the clock gave no UTC time\n"],
          some 2)),
    ("fetch: the store's faults = io — no store, its lock held elsewhere or faulted (no " ++
        "unlock), a failed replace (F3, L5)",
      fun _ =>
      fetchRun (store := .error "no cache") == (["store", "err:infra io: no cache\n"], some 2) &&
        fetchRun (lock := .stayedLocked) ==
          (["store", "lock", "err:infra io: the library store of " ++ src ++ " stayed locked\n"],
            some 2) &&
        fetchRun (lock := .fault "EACCES") ==
          (["store", "lock", "err:infra io: the library store of " ++ src ++ ": EACCES\n"],
            some 2) &&
        fetchRun (put := .error "EIO") ==
          (front ++
              ["feed", "clock", putText first, "unlock",
                "err:infra io: the library store of " ++ src ++ " could not be written: EIO\n"],
            some 2)),
    ("fetch: a fetched commit outside 40 hex digits = internal, nothing written", fun _ =>
      fetchRun (feed := .ok ("xyz", feedBytes)) ==
        (front ++ ["feed", "unlock", "err:internal: the library fetch gave no commit id\n"],
          some 2))]

end FetchT
