import FvdepCore.Grow.Config
import FvdepCore.Grow.Ranking

namespace GrowCodecT

open FvdepCore.Grow FvdepCore.Grow.Text

def parses (s pkg : String) (ver variant : Option String) (eco : Eco := .npm) : Bool :=
  match Target.parse s with
  | some t => t.eco == eco && t.pkg == pkg && t.ver == ver && t.variant == variant && t.text == s
  | none => false

def refusesTarget (s : String) : Bool := (Target.parse s).isNone

def stateText (s : String) : ByteArray := (s ++ "\n").toUTF8

def emptyText : String :=
  "{\"attempts\":[],\"next\":1,\"qnext\":1,\"queue\":[]," ++ "\"ranking\":null,\"schema\":1}"

def oid (c : Char) : String := String.ofList (List.replicate 40 c)

def attemptText (n : Nat) (ended : String) : String :=
  "{\"base\":\"" ++ oid 'a' ++ "\",\"end\":" ++ ended ++
    ",\"files\":[],\"inputs\":[],\"lease\":4600,\"n\":" ++
    toString n ++
    ",\"queued\":null,\"ranking\":\"" ++
    String.ofList (List.replicate 64 'b') ++
    "\",\"reserved\":60,\"source\":\"ranking\",\"started\":1000," ++
    "\"stops\":[],\"target\":\"npm:ms@2.1.3\"}"

def stateWith (atts : List String) (next : Nat) : String :=
  "{\"attempts\":[" ++ ",".intercalate atts ++ "],\"next\":" ++ toString next ++
    ",\"qnext\":1,\"queue\":[],\"ranking\":null,\"schema\":1}"

def decodes (s : String) : Bool :=
  match decodeState (stateText s) with
  | .ok st =>
    match encodeState st with
    | .ok b => b.data == (stateText s).data
    | .error _ => false
  | .error _ => false

def refusedAt (s path : String) : Bool :=
  match decodeState (stateText s) with
  | .error (.doc e) => FvdepCore.Doc.pointer e.path == path
  | _ => false

def snapText (entries : List (Nat × String)) (start stop : String) : String :=
  "{\"entries\":[" ++
    ",".intercalate
      (entries.map fun x => "{\"downloads\":" ++ toString x.1 ++ ",\"pkg\":\"" ++ x.2 ++ "\"}") ++
    "],\"fetched\":1000,\"period\":{\"end\":\"" ++
    stop ++
    "\",\"start\":\"" ++
    start ++
    "\"},\"schema\":1,\"source\":\"file x\"}"

def snapOk (s : String) : Bool :=
  match decodeSnapshot (stateText s) with
  | .ok _ => true
  | .error _ => false

def snapAt (s path : String) : Bool :=
  match decodeSnapshot (stateText s) with
  | .error (.doc e) => FvdepCore.Doc.pointer e.path == path
  | _ => false

def cfg (s : String) : Except String Config :=
  match FvdepCore.Scan.Toml.read s.toUTF8 with
  | .ok t => configOf t
  | .error _ => .error "toml"

def cfgOk (s : String) (f : Config → Bool) : Bool :=
  match cfg s with
  | .ok c => f c
  | .error _ => false

def cfgErr (s cause : String) :
    Bool := match cfg s with
  | .error e => e == cause
  | .ok _ => false

def cases : List (String × (Unit → Bool)) :=
  [("grow text: Q1 targets parse to their parts + print back", fun _ =>
      parses "npm:semver@7.8.6" "semver" (some "7.8.6") none &&
        parses "npm:@types/node" "@types/node" none none &&
        parses "npm:a-b.c@1.0.0-rc.1#ssr-mode" "a-b.c" (some "1.0.0-rc.1") (some "ssr-mode") &&
        isPid "npm:ms@2.1.3" &&
        !isPid "npm:ms" &&
        isTarget "npm:ms" &&
        parses "crates:Inflector@0.11.4" "Inflector" (some "0.11.4") none .crates &&
        parses "crates:serde_json" "serde_json" none none .crates &&
        parses "pypi:pyjwt@2.15.1#urls" "pyjwt" (some "2.15.1") (some "urls") .pypi &&
        isPid "pypi:x@1"),
    ("grow text: Q1 refusals per ecosystem — crates' + PyPI's name classes, npm's scope", fun _ =>
      refusesTarget "crates:9lives" && refusesTarget "crates:a.b" && refusesTarget "crates:@a/b" &&
        refusesTarget ("crates:a" ++ String.ofList (List.replicate 64 'b')) &&
        isTarget ("crates:a" ++ String.ofList (List.replicate 63 'b')) &&
        refusesTarget "pypi:PyJWT" &&
        refusesTarget "pypi:a_b" &&
        refusesTarget "pypi:a.b" &&
        refusesTarget "pypi:a--b" &&
        refusesTarget "pypi:-a" &&
        refusesTarget "crates:"),
    ("grow text: Q1 refusals (another ecosystem, empty parts, I1's classes, the cap)", fun _ =>
      refusesTarget "gem:x@1" && refusesTarget "npmx@1" && refusesTarget "npm:" &&
        refusesTarget "npm:a@" &&
        refusesTarget "npm:a#" &&
        refusesTarget "npm:a#Bad" &&
        refusesTarget "npm:a..b" &&
        refusesTarget "npm:.a" &&
        refusesTarget "npm:@scope" &&
        refusesTarget "npm:a@.1" &&
        refusesTarget ("npm:" ++ String.ofList (List.replicate 253 'a'))),
    ("grow text: S4 names + URLs", fun _ =>
      isName "transcript.jsonl" && !isName ".hidden" && !isName "a/b" &&
        isUrl "https://registry.npmjs.org/ms/-/ms-2.1.3.tgz" &&
        !isUrl "http://x.org/" &&
        !isUrl "https://user@x.org/" &&
        !isUrl "https://" &&
        !isUrl "https://x.org/a b" &&
        !isUrl "https://x\\y/"),
    ("grow text: S6 Gregorian dates + the six-day window", fun _ =>
      isDate "2024-02-29" && !isDate "2023-02-29" && !isDate "2100-02-29" && isDate "2000-02-29" &&
        !isDate "2026-13-01" &&
        !isDate "2026-1-01" &&
        sixDays "2026-12-10" "2026-12-16" &&
        sixDays "2026-12-28" "2027-01-03" &&
        sixDays "2024-02-26" "2024-03-03" &&
        sixDays "2023-02-26" "2023-03-04" &&
        !sixDays "2026-12-10" "2026-12-17"),
    ("grow state: the empty state's canonical bytes round trip (S4)", fun _ =>
      match encodeState State.empty with
      | .ok b => b.data == (stateText emptyText).data && decodes emptyText
      | .error _ => false),
    ("grow state: an attempt round trips; two open attempts refused at the second's end (S4 (2))",
      fun _ =>
      decodes (stateWith [attemptText 1 "null"] 2) &&
        refusedAt (stateWith [attemptText 1 "null", attemptText 2 "null"] 3) "/attempts/1/end"),
    ("grow state: attempt numbers ascending + below next (S4 (1))", fun _ =>
      refusedAt (stateWith [attemptText 2 "null"] 2) "/attempts/0/n" &&
        refusedAt
          (stateWith
            [attemptText 2
                ("{\"admission\":null,\"at\":1500,\"charged\":9,\"reason\":\"r\"," ++
                  "\"result\":\"abandoned\",\"tip\":null}"),
              attemptText 1 "null"]
            5)
          "/attempts/1/n"),
    ("grow state: an end's relations (S4 (3))", fun _ =>
      decodes
          (stateWith
            [attemptText 1
                ("{\"admission\":null,\"at\":1500,\"charged\":9,\"reason\":\"r\"," ++
                  "\"result\":\"abandoned\",\"tip\":null}")]
            2) &&
        refusedAt
          (stateWith
            [attemptText 1
                ("{\"admission\":null,\"at\":4600,\"charged\":9,\"reason\":\"r\"," ++
                  "\"result\":\"abandoned\",\"tip\":null}")]
            2)
          "/attempts/0/end/at" &&
        refusedAt
          (stateWith
            [attemptText 1
                ("{\"admission\":null,\"at\":1500,\"charged\":9,\"reason\":null," ++
                  "\"result\":\"abandoned\",\"tip\":null}")]
            2)
          "/attempts/0/end/reason"),
    ("grow state: D5's order — missing before a member's value; an end judged whole (S4)", fun _ =>
      refusedAt "{\"attempts\":[],\"next\":\"x\",\"queue\":[],\"ranking\":null,\"schema\":1}"
          "/qnext" &&
        refusedAt (stateWith [attemptText 1 "{\"at\":1}"] 2) "/attempts/0/end"),
    ("grow ranking: a snapshot decodes; order, repeats + the window refused at their element (S6)",
      fun _ =>
      snapOk (snapText [(9, "b"), (9, "c"), (3, "a")] "2026-12-10" "2026-12-16") &&
        snapAt (snapText [(9, "c"), (9, "b")] "2026-12-10" "2026-12-16") "/entries/1" &&
        snapAt (snapText [(9, "b"), (3, "b")] "2026-12-10" "2026-12-16") "/entries/1/pkg" &&
        snapAt (snapText [(9, "b")] "2026-12-10" "2026-12-17") "/period/end" &&
        snapAt (snapText [] "2026-12-10" "2026-12-16") "/entries"),
    ("grow ranking: the read checks the name = the bytes' SHA-256 (S6)", fun _ =>
      let b := stateText (snapText [(9, "b")] "2026-12-10" "2026-12-16")
      (match readSnapshot (fun _ => "x") "x" (.bytes b) with
        | .valid _ => true
        | _ => false) &&
        match readSnapshot (fun _ => "y") "x" (.bytes b) with
        | .damaged _ => true
        | _ => false),
    ("grow config: defaults, a set key, the cross-key bound (S5)", fun _ =>
      readConfig "c" .absent == .ok Config.defaults && Config.defaults.daily == 480 &&
        cfgOk "schema = 1\ndaily_minutes = 60\nattempt_minutes = 30\n"
          (fun c => c.daily == 60 && c.attempt == 30 && c.resolveLimit == 50) &&
        cfgErr "schema = 1\nattempt_minutes = 600\ndaily_minutes = 300\n"
          "attempt_minutes: 600 exceeds daily_minutes 300"),
    ("grow config: the first bad member in document order, schema first (S5)", fun _ =>
      cfgErr "daily_minutes = 1\n" "schema: missing" && cfgErr "schema = 2\n" "schema: must be 1" &&
        cfgErr "schema = 1\nzzz = 1\ndaily_minutes = 0\n" "zzz: unknown key" &&
        cfgErr "schema = 1\ndaily_minutes = \"x\"\n" "daily_minutes: not an integer" &&
        cfgErr "schema = 1\nresolve_limit = 1001\n" "resolve_limit: 1001 is outside 1–1000")]

end GrowCodecT
