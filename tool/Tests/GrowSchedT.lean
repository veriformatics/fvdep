import FvdepCore.Grow.Select
import Tests.Doc

namespace GrowSchedT

open FvdepCore.Grow FvdepCore.Index

/-- A clock reading on day 11: 613 minutes before the UTC day's end. -/
def now0 : Nat := 1000000

def cfg : Config := Config.defaults

def endOf (r : FvdepCore.Grow.Result) (time : Nat) (charged : Nat := 5)
    (reason : Option String := none) : End := ⟨none, time, charged, reason, r, none⟩

/-- Attempt `n` for `target`, reserved 60 minutes. -/
def att (n : Nat) (target : String) (e : Option End) (lease : Nat := now0 + 3600)
    (started : Nat := now0 - 7201) (queued : Option Nat := none) : Attempt :=
  ⟨Doc.cm, e, [], [], lease, n, queued, none, 60, if queued.isSome then .queue else .ranking,
    started, [], target⟩

/-- A state over the attempts + a queue of these targets (ids 1, 2, …). -/
def stOf (as : List Attempt) (queue : List String := []) (ranking : Option String := none)
    (next : Nat := as.length + 1) : State :=
  ⟨as, next, queue.length + 1, (List.range queue.length).zipWith (fun k t => ⟨1, k + 1, t⟩) queue,
    ranking⟩

def snapOf (pkgs : List String) : Snapshot :=
  ⟨pkgs.map fun p => ⟨1, p⟩, 0, "2026-12-16", "2026-12-10", "file x"⟩

/-- A base index with these profile rows + removed profile records. -/
def idx (rows : List (Area × String)) (removed : List String := []) : IndexFile :=
  ⟨"t", [], [], removed.map (fun p => ⟨.profile p, ⟨1, 0, 0⟩, "d", Doc.cm, "t"⟩),
    some (rows.map fun r => ⟨r.1, r.2, ⟨1, 0, 0⟩, "M", "d", "a", "r", [], [], [], []⟩)⟩

abbrev Tbl : Type := List ((String × Option String) × Answer Unit)

/-- The registry's answers by request; an unlisted request = a fault. -/
def answers (tbl : Tbl) (r : Req) : Answer Unit :=
  match tbl.lookup (r.pkg, r.ver) with
  | some a => a
  | none => .fault "unasked"

def skipText : Skip → String
  | .unavailable => "unavailable"
  | .unsupported e => "unsupported: " ++ e
  | .admitted m => s!"admitted at attempt {m}"
  | .declined m => s!"declined at attempt {m}"
  | .backoff e => s!"in backoff until {e}"
  | .listed k => "listed: the library lists " ++ k

def resText : Res Unit → String
  | .live a => s!"live {a.n}"
  | .budget .dayEnds => "budget: the day ends"
  | .budget (.budget u d) => s!"budget {u} of {d}"
  | .empty => "empty"
  | .limit k w => s!"limit {k} ({w} walked)"
  | .fault r e => s!"fault {r.pkg}: {e}"
  | .none q r => s!"none ({q} queued, {r} ranked)"
  | .pick c key r _ => s!"pick {c.target.text} as {key} ({r} minutes)"

/-- The requests asked, then the skips in walk order, then the result. -/
def run (st : State) (snap : Option Snapshot := none) (b : IndexFile := idx []) (tbl : Tbl := [])
    (c : Config := cfg) (now : Nat := now0) (memo : List (Req × Answer Unit) := []) : List String :=
  let t := (select c st snap now memo : Sel Unit).trace b (answers tbl)
  t.1.map (fun r => "ask " ++ r.pkg ++ (r.ver.map ("@" ++ ·)).getD "") ++
    t.2.skips.map (fun s => s!"skip {s.1.target.text}: {skipText s.2}") ++
    [resText t.2.res]

def isDone : Sel Unit → Bool
  | .done _ => true
  | _ => false

def isBase : Sel Unit → Bool
  | .base _ => true
  | _ => false

def bOk (r : Except BudgetStop Nat) (n : Nat) : Bool :=
  match r with
  | .ok m => m == n
  | .error _ => false

def bErr (r : Except BudgetStop Nat) (s : BudgetStop) : Bool :=
  match r with
  | .error t => t == s
  | .ok _ => false

def sOk (r : Except Refusal State) (f : State → Bool) : Bool :=
  match r with
  | .ok s => f s
  | .error _ => false

def sErr (r : Except Refusal State) (x : Refusal) : Bool :=
  match r with
  | .error y => y == x
  | .ok _ => false

def fOk (r : Except FenceStop Attempt) (a : Attempt) : Bool :=
  match r with
  | .ok b => b == a
  | .error _ => false

def fErr (r : Except FenceStop Attempt) (s : FenceStop) : Bool :=
  match r with
  | .error t => t == s
  | .ok _ => false

def digest : String := String.ofList (List.replicate 64 'a')

def inputOf (k : Nat) : Input := .stored now0 1 s!"{k}-x" digest "https://x.org/a"

def recOf (name : String) : Rec := ⟨1, name, digest⟩

/-- An end carrying an admission record + its tip (`admitted`, `drafted`, `refused`). -/
def endAdm (r : FvdepCore.Grow.Result) (why : Option String) : End :=
  { endOf r now0 121 (reason := why) with
    admission := some (recOf "t"), tip := some Doc.cm }

/-- Stop `k` of an `admit` at `t`. -/
def stopOf (k : Nat) (t : Nat := now0) : Stop := ⟨t, s!"s{k}", .growth, Doc.cm⟩

def cases : List (String × (Unit → Bool)) :=
  [("grow select: no queue + no snapshot = empty, before the base read (E2, E5)", fun _ =>
      isDone (select cfg State.empty none now0 [] : Sel Unit) && run State.empty == ["empty"]),
    ("grow select: a live attempt, then B2, then the empty check, each before the base read (E5)",
      fun _ =>
      let e470 := some (endOf .abandoned (now0 - 100) 470)
      run (stOf [att 1 "npm:ms@2.1.3" none] ["npm:aa"]) == ["live 1"] &&
        run (stOf [] ["npm:aa"]) (now := 1036741) == ["budget: the day ends"] &&
        run (stOf [att 1 "npm:x@1.0.0" e470]) == ["budget 470 of 480"] &&
        run (stOf [att 1 "npm:ms@2.1.3" none (lease := now0)]) == ["empty"] &&
        run State.empty (now := 1036741) == ["budget: the day ends"] &&
        isBase (select cfg (stOf [] ["npm:aa"]) none now0 [] : Sel Unit)),
    ("grow select: the queue, then the snapshot; the skips in order; the pick's key + " ++
        "reservation (E2, E4, E5)",
      fun _ =>
      run (stOf [] ["npm:aa"] (some "r")) (some (snapOf ["bb", "cc"])) (tbl :=
          [(("aa", none), .unavailable), (("bb", none), .unsupported "no sha512 token"),
            (("cc", none), .found "1.2.3" ())]) ==
        ["ask aa", "ask bb", "ask cc", "skip npm:aa: unavailable",
          "skip npm:bb: unsupported: no sha512 token",
          "pick npm:cc as npm:cc@1.2.3 (240 minutes)"]),
    ("grow select: a registry version holding `#` = unsupported, so a key never names another " ++
        "variant (E2, E4)",
      fun _ =>
      run (stOf [] [] (some "r")) (some (snapOf ["foo", "bar", "baz"])) (tbl :=
          [(("foo", none), .found "1.0.0#bar" ()), (("bar", none), .found "1.0.0 x" ()),
            (("baz", none), .found "2.0.0" ())]) ==
        ["ask foo", "ask bar", "ask baz",
          "skip npm:foo: unsupported: npm:foo@1.0.0#bar is not a valid profile id",
          "skip npm:bar: unsupported: npm:bar@1.0.0 x is not a valid profile id",
          "pick npm:baz as npm:baz@2.0.0 (240 minutes)"]),
    ("grow select: a pinned queue entry asks its version; another version = unsupported (I5, E2)",
      fun _ =>
      run (stOf [] ["npm:ms@2.1.3"]) (tbl := [(("ms", some "2.1.3"), .found "2.1.4" ())]) ==
        ["ask ms@2.1.3", "skip npm:ms@2.1.3: unsupported: the registry names version 2.1.4",
          "none (1 queued, 0 ranked)"]),
    ("grow select: resolve_limit counts new requests; a memoized candidate is still judged (E2)",
      fun _ =>
      let c1 : Config := { cfg with resolveLimit := 1 }
      let b := idx [(.published, "npm:ms@2.1.3")]
      let ms : Tbl := [(("ms", none), .found "2.1.3" ())]
      run (stOf [] ["npm:ms", "npm:ms#x"]) (b := b) (tbl := ms) (c := c1) ==
          ["ask ms", "skip npm:ms: listed: the library lists npm:ms@2.1.3",
            "pick npm:ms#x as npm:ms@2.1.3#x (240 minutes)"] &&
        run (stOf [] ["npm:ms", "npm:zz"]) (b := b) (tbl := ms) (c := c1) ==
          ["ask ms", "skip npm:ms: listed: the library lists npm:ms@2.1.3", "limit 1 (1 walked)"]),
    ("grow select: a seed memo (A3's redo): its answers reused without a request + counted by " ++
        "resolve_limit (E2)",
      fun _ =>
      let c1 : Config := { cfg with resolveLimit := 1 }
      let seed : List (Req × Answer Unit) := [(⟨.npm, "aa", none⟩, .unavailable)]
      run (stOf [] ["npm:aa", "npm:bb"]) (memo := seed) (tbl :=
            [(("bb", none), .found "1.0.0" ())]) ==
          ["ask bb", "skip npm:aa: unavailable", "pick npm:bb as npm:bb@1.0.0 (240 minutes)"] &&
        run (stOf [] ["npm:aa", "npm:bb"]) (memo := seed) (c := c1) (tbl :=
            [(("bb", none), .found "1.0.0" ())]) ==
          ["skip npm:aa: unavailable", "limit 1 (1 walked)"]),
    ("grow select: a transport fault ends the walk, nothing more asked (E2)", fun _ =>
      run (stOf [] ["npm:aa", "npm:bb", "npm:cc"]) (tbl :=
          [(("aa", none), .unavailable), (("bb", none), .fault "timeout")]) ==
        ["ask aa", "ask bb", "skip npm:aa: unavailable", "fault bb: timeout"]),
    ("grow select: an admitted key skips (its own attempts alone); declined skips on the " ++
        "snapshot path alone (E1, E4)",
      fun _ =>
      let k := "npm:cc@1.2.3"
      let tbl : Tbl :=
        [(("cc", none), .found "1.2.3" ()), (("cc", some "1.2.3"), .found "1.2.3" ())]
      let adm := [att 3 k (some (endOf .admitted (now0 - 10)))]
      let dec := [att 4 k (some (endOf .declined (now0 - 10) (reason := some "out of scope")))]
      run (stOf adm [k] (some "r")) (some (snapOf ["cc"])) (tbl := tbl) ==
          ["ask cc@1.2.3", "ask cc", "skip npm:cc@1.2.3: admitted at attempt 3",
            "skip npm:cc: admitted at attempt 3", "none (1 queued, 1 ranked)"] &&
        run (stOf dec [k] (some "r")) (some (snapOf ["cc"])) (tbl := tbl) ==
          ["ask cc@1.2.3", "pick npm:cc@1.2.3 as npm:cc@1.2.3 (240 minutes)"] &&
        run (stOf dec [] (some "r")) (some (snapOf ["cc"])) (tbl := tbl) ==
          ["ask cc", "skip npm:cc: declined at attempt 4", "none (0 queued, 1 ranked)"] &&
        run (stOf [att 3 "npm:dd@1.0.0" (some (endOf .admitted (now0 - 10)))] [] (some "r"))
            (some (snapOf ["cc"])) (tbl := tbl) ==
          ["ask cc", "pick npm:cc as npm:cc@1.2.3 (240 minutes)"]),
    ("grow select: refused + drafted ends set the backoff from their latest end, doubling; it " ++
        "ends at its time, then the listing counts; an abandoned end sets none (E1, E3)",
      fun _ =>
      let k := "npm:cc@1.2.3"
      let tbl : Tbl := [(("cc", none), .found "1.2.3" ())]
      let snap := some (snapOf ["cc"])
      let one := [att 1 k (some (endOf .refused (now0 - 3600) (reason := some "kernel")))]
      let two :=
        [att 1 k (some (endOf .refused (now0 - 7000) (reason := some "kernel"))),
          att 2 k (some (endOf .drafted (now0 - 3600)))]
      let late :=
        [att 1 k (some (endOf .refused (now0 - 3600) (reason := some "kernel"))),
          att 2 k (some (endOf .drafted (now0 - 7000)))]
      run (stOf one [] (some "r")) snap (tbl := tbl) ==
          ["ask cc", s!"skip npm:cc: in backoff until {now0 + 82800}",
            "none (0 queued, 1 ranked)"] &&
        run (stOf two [] (some "r")) snap (tbl := tbl) ==
          ["ask cc", s!"skip npm:cc: in backoff until {now0 + 169200}",
            "none (0 queued, 1 ranked)"] &&
        run (stOf one [] (some "r")) snap (tbl := tbl) (now := now0 + 82800) ==
          ["ask cc", "pick npm:cc as npm:cc@1.2.3 (240 minutes)"] &&
        run
            (stOf [att 1 k (some (endOf .abandoned (now0 - 3600) (reason := some "paused")))] []
              (some "r"))
            snap (tbl := tbl) ==
          ["ask cc", "pick npm:cc as npm:cc@1.2.3 (240 minutes)"] &&
        run (stOf late [] (some "r")) snap (tbl := tbl) ==
          ["ask cc", s!"skip npm:cc: in backoff until {now0 + 169200}",
            "none (0 queued, 1 ranked)"] &&
        run (stOf one [] (some "r")) snap (b := idx [(.published, k)]) (tbl := tbl) (now :=
            now0 + 82800) ==
          ["ask cc", "skip npm:cc: listed: the library lists npm:cc@1.2.3",
            "none (0 queued, 1 ranked)"]),
    ("grow select: a published row or a removed record lists a key; a preview row does not (E3)",
      fun _ =>
      let k := "npm:ms@2.1.3"
      listed (idx [(.published, k)]) k && !listed (idx [(.preview, k)]) k &&
        listed (idx [] [k]) k &&
        !listed (idx [] [k]) "npm:ms@2.1.4" &&
        !listed ⟨"t", [], [], [], none⟩ k),
    ("grow select: no eligible candidate counts the queue + the snapshot `ranking` names (E5)",
      fun _ =>
      let tbl : Tbl := [(("aa", none), .unavailable), (("bb", none), .unavailable)]
      run (stOf [] ["npm:aa"] (some "r")) (some (snapOf ["bb"])) (tbl := tbl) ==
          ["ask aa", "ask bb", "skip npm:aa: unavailable", "skip npm:bb: unavailable",
            "none (1 queued, 1 ranked)"] &&
        run (stOf [] ["npm:aa"]) (some (snapOf ["bb"])) (tbl := tbl) ==
          ["ask aa", "skip npm:aa: unavailable", "none (1 queued, 0 ranked)"]),
    ("grow budget: attempt_minutes cut at the window's end; under a minute left = the " ++
        "day's stop (B2)",
      fun _ =>
      bOk (budgetCheck cfg [] now0) 240 && bOk (budgetCheck cfg [] (1036800 - 600)) 10 &&
        bErr (budgetCheck cfg [] (1036800 - 59)) .dayEnds &&
        bOk (budgetCheck cfg [] (FvdepCore.Grow.Text.maxTime - 120)) 2 &&
        bErr (budgetCheck cfg [] (FvdepCore.Grow.Text.maxTime - 59)) .dayEnds),
    ("grow budget: used(today) = today's charges + open reservations; past daily_minutes = the " ++
        "budget stop (B1, B2)",
      fun _ =>
      let e470 := some (endOf .abandoned (now0 - 100) 470)
      let open1 := [att 1 "npm:x@1.0.0" none (lease := now0)]
      bErr (budgetCheck cfg [att 1 "npm:x@1.0.0" e470] now0) (.budget 470 480) &&
        bOk (budgetCheck cfg [att 1 "npm:x@1.0.0" e470 (started := 900000)] now0) 240 &&
        bErr (budgetCheck { cfg with daily := 250 } open1 now0) (.budget 60 250) &&
        bOk (budgetCheck { cfg with daily := 300 } open1 now0) 240),
    ("grow budget: the backoff doubles from backoff_hours up to backoff_max_hours (E1)", fun _ =>
      backoffHours cfg 1 == 24 && backoffHours cfg 2 == 48 && backoffHours cfg 3 == 96 &&
        backoffHours cfg 6 == 768 &&
        backoffHours cfg 7 == 768 &&
        backoffHours cfg 1000 == 768 &&
        backoffHours
            { cfg with
              backoff := 5, backoffMax := 7 }
            2 ==
          7),
    ("grow step: queue add appends the next id; a repeat, then exhausted ids, refused (Q2)",
      fun _ =>
      sOk (step cfg State.empty now0 (.enqueue "npm:ms"))
          (fun s => s.queue == [(⟨now0, 1, "npm:ms"⟩ : QEntry)] && s.qnext == 2) &&
        sErr (step cfg (stOf [] ["npm:ms"]) now0 (.enqueue "npm:ms")) .queued &&
        sErr (step cfg { State.empty with qnext := maxNext } now0 (.enqueue "npm:ms")) .queueIds &&
        sErr (step cfg { stOf [] ["npm:ms"] with qnext := maxNext } now0 (.enqueue "npm:ms"))
          .queued),
    ("grow step: queue remove drops the target's entries; an absent target refused (Q3)", fun _ =>
      sOk (step cfg (stOf [] ["npm:ms", "npm:zz"]) now0 (.dequeue "npm:ms"))
          (fun s => s.queue.map (·.target) == ["npm:zz"]) &&
        sErr (step cfg State.empty now0 (.dequeue "npm:ms")) .notQueued),
    ("grow step: rank names the current snapshot (K3)", fun _ =>
      sOk (step cfg (stOf [] ["npm:ms"]) now0 (.rank "abc"))
        (fun s => s == { stOf [] ["npm:ms"] with ranking := some "abc" })),
    ("grow step: start checks the numbers, a live attempt, B2, then the pick, in that order (A3)",
      fun _ =>
      let p : Pick := ⟨"npm:ms@2.1.3", .ranked⟩
      let live := att 1 "npm:x@1.0.0" none
      let late := att 1 "npm:x@1.0.0" none (lease := 1036800)
      let go (st : State) (t : Nat) (q : Pick) : Except Refusal State :=
        step cfg st t (.start q Doc.cm [])
      sErr (go (stOf [live] (ranking := some "r") (next := maxNext)) now0 p) .attemptIds &&
        sErr (go (stOf [live] (ranking := some "r")) now0 p) (.live live) &&
        sErr (go (stOf [late] (ranking := some "r")) 1036741 p) (.live late) &&
        sErr (go (stOf [] (ranking := some "r")) 1036741 p) (.budget .dayEnds) &&
        sErr (go (stOf []) 1036741 p) (.budget .dayEnds) &&
        sErr (go (stOf []) now0 p) .pick &&
        sErr (go (stOf [] (ranking := some "r")) now0 ⟨"npm:ms", .ranked⟩) .pick &&
        sErr (go (stOf [] ["npm:ms#x"]) now0 ⟨"npm:ms@2.1.3", .queued 1⟩) .pick),
    ("grow step: start ends an expired attempt as superseded at its lease, then opens " ++
        "attempt next (A1, A3, B3)",
      fun _ =>
      let old := att 1 "npm:x@1.0.0" none (lease := now0)
      sOk
          (step cfg (stOf [old] (ranking := some "r")) now0
            (.start ⟨"npm:ms@2.1.3", .ranked⟩ Doc.cm []))
          (fun s =>
            s.next == 3 &&
              s.attempts.map (fun a => (a.n, a.ended)) ==
                [(1, some (endOf .superseded now0 60)), (2, none)] &&
              s.attempts.getLast?.map
                  (fun a => (a.lease, a.reserved, a.started, a.ranking, a.target)) ==
                some (now0 + 14400, 240, now0, some "r", "npm:ms@2.1.3")) &&
        sOk
          (step cfg (stOf [] ["npm:ms"] (some "r")) now0
            (.start ⟨"npm:ms@2.1.3", .queued 1⟩ Doc.cm []))
          (fun s =>
            s.attempts.map (fun a => (a.queued, a.ranking, a.source == .queue)) ==
              [(some 1, none, true)])),
    ("grow fence: unknown, expired, superseded, ended; attach takes an ended attempt, " ++
        "a superseded one apart (A4, A8)",
      fun _ =>
      let ok := att 1 "npm:x@1.0.0" none
      let exp := att 1 "npm:x@1.0.0" none (lease := now0)
      let sup := att 1 "npm:x@1.0.0" (some (endOf .superseded now0 60))
      let adm := att 1 "npm:x@1.0.0" (some (endOf .admitted now0))
      fOk (fence false [ok] 1 now0) ok && fErr (fence false [ok] 2 now0) .unknown &&
        fErr (fence false [exp] 1 now0) (.expired now0) &&
        fErr (fence true [exp] 1 now0) (.expired now0) &&
        fErr (fence true [sup] 1 now0) .superseded &&
        fErr (fence false [adm] 1 now0) (.ended .admitted) &&
        fOk (fence true [adm] 1 now0) adm),
    ("grow step: an end charges the minutes since the start rounded up; an admitted or declined " ++
        "queue attempt leaves the queue (A5, A6, B4, Q5)",
      fun _ =>
      let st := stOf [att 1 "npm:ms@2.1.3" none (queued := some 1)] ["npm:ms", "npm:zz"]
      sOk (step cfg st now0 (.close 1 (.declined "out of scope") []))
          (fun s =>
            s.attempts.map (·.ended) ==
                [some (endOf .declined now0 121 (reason := some "out of scope"))] &&
              s.queue.map (·.id) == [2]) &&
        sOk (step cfg st now0 (.close 1 (.abandoned "paused") []))
          (fun s => s.queue.map (·.id) == [1, 2]) &&
        sOk (step cfg st now0 (.close 1 (.admitted Doc.cm (recOf "t")) []))
          (fun s =>
            s.attempts.map (·.ended) == [some (endAdm .admitted none)] &&
              s.queue.map (·.id) == [2]) &&
        sOk (step cfg st now0 (.close 1 (.drafted Doc.cm (recOf "t")) []))
          (fun s =>
            s.attempts.map (·.ended) == [some (endAdm .drafted none)] &&
              s.queue.map (·.id) == [1, 2]) &&
        sOk (step cfg st now0 (.close 1 (.refused Doc.cm (recOf "t") "kernel") []))
          (fun s =>
            s.attempts.map (·.ended) == [some (endAdm .refused (some "kernel"))] &&
              s.queue.map (·.id) == [1, 2]) &&
        sErr (step cfg st (now0 + 3600) (.close 1 (.abandoned "late") []))
          (.fenced 1 (.expired (now0 + 3600)))),
    ("grow step: input, stop + file slots, new names alone; attach adds files to an " ++
        "ended attempt (A5, A7, A8, S7)",
      fun _ =>
      let a := att 1 "npm:ms@2.1.3" none
      let adm := att 1 "npm:ms@2.1.3" (some (endOf .admitted now0))
      let full : Attempt := { a with inputs := (List.range 16).map inputOf }
      sErr (step cfg (stOf [full]) now0 (.input 1 (inputOf 16))) (.inputs 1) &&
        sErr (step cfg (stOf [{ a with inputs := [inputOf 0] }]) now0 (.input 1 (inputOf 0)))
          (.names 1) &&
        sOk (step cfg (stOf [a]) now0 (.input 1 (inputOf 0)))
          (fun s => s.attempts.map (·.inputs) == [[inputOf 0]]) &&
        sOk (step cfg (stOf [a]) now0 (.stop 1 .growth "a path outside the draft" Doc.cm))
          (fun s =>
            s.attempts.map (·.stops) ==
              [[(⟨now0, "a path outside the draft", .growth, Doc.cm⟩ : Stop)]]) &&
        sErr
          (step cfg (stOf [a]) now0
            (.close 1 (.abandoned "x") ((List.range 65).map fun k => recOf s!"f{k}")))
          (.files 1) &&
        sErr (step cfg (stOf [adm]) now0 (.attach 1 [recOf "a", recOf "a"])) (.names 1) &&
        sErr (step cfg (stOf [a]) now0 (.close 1 (.abandoned "x") [recOf "a", recOf "a"]))
          (.names 1) &&
        sErr
          (step cfg (stOf [{ a with stops := (List.range 64).map fun k => stopOf k }]) now0
            (.stop 1 .growth "x" Doc.cm))
          (.stops 1) &&
        sOk (step cfg (stOf [adm, { a with n := 2 }]) now0 (.input 2 (inputOf 0)))
          (fun s => s.attempts.map (·.inputs) == [[], [inputOf 0]]) &&
        sOk (step cfg (stOf [adm]) (now0 + 999999) (.attach 1 [recOf "a"]))
          (fun s => s.attempts == [{ adm with files := [recOf "a"] }])),
    ("grow clock: the state's latest time = the largest added, started, end, stop + input " ++
        "time (B6)",
      fun _ =>
      let a := att 1 "npm:ms@2.1.3" none
      FvdepCore.Grow.latest State.empty == 0 && FvdepCore.Grow.latest (stOf [] ["npm:aa"]) == 1 &&
        FvdepCore.Grow.latest (stOf [a] ["npm:aa"]) == now0 - 7201 &&
        FvdepCore.Grow.latest (stOf [att 1 "npm:ms@2.1.3" (some (endOf .admitted (now0 + 5)))]) ==
          now0 + 5 &&
        FvdepCore.Grow.latest (stOf [{ a with stops := [stopOf 0 (now0 + 9)] }]) == now0 + 9 &&
        FvdepCore.Grow.latest
            (stOf [{ a with inputs := [.stored (now0 + 7) 1 "1-x" digest "u"] }]) ==
          now0 + 7 &&
        FvdepCore.Grow.latest
            (stOf [{ a with inputs := [.absent "gone" (now0 + 8) "2-x" none] }]) ==
          now0 + 8)]

end GrowSchedT
