import FvdepCore.Plan
import FvdepIO.Git

/-! I7's HTTP (contract `docs/contracts/U13-growth.md` I7; ledger residue `http`): one `curl` from
`PATH` per request, argv without a shell, the environment `LANG=C` + `PATH` alone (no proxy,
`HOME` or `CURL_HOME`), its own process group (`FvdepIO.Git.spawn`: the group recorded + the
four interrupts forwarded), stdin `/dev/null`, stdout = the written status (at most 64 bytes),
stderr's head (4 KiB), a backstop 10 s past `--max-time` killing the group. The decisions over the
observation (the status, the accepted set, the answer's cap) = `FvdepCore.Grow.Rank`. Tested,
never proved. -/

namespace FvdepIO.Http

/-- I7: curl's arguments after its name — `-q` first (no `.curlrc`), https alone, TLS 1.2 or
later, no redirect, the answer's cap + the request's time, the client name, the output file, the
status written on stdout, the URL last. -/
def args (url : String) (cap secs : Nat) (out : String) : List String :=
  ["-q", "--silent", "--show-error", "--globoff", "--proto", "=https", "--tlsv1.2", "--max-redirs",
    "0", "--max-filesize", toString cap, "--max-time", toString secs, "--user-agent",
    "package-growth-client/1", "--output", out, "--write-out", "%{http_code}", url]

/-- The backstop past `--max-time`, in seconds: curl's own timeout ends a run first (exit 28). -/
def backstopSecs : Nat := 10

/-- One request into `<dir>/answer`: an earlier answer removed first (an answer read later is
this run's alone), then curl (`args`) under `LANG=C` + the caller's `PATH`, its group killed
past the backstop or past 64 bytes of stdout, then reaped. -/
def request (url : String) (cap secs : Nat) (dir : String) : IO FvdepCore.Grow.HttpObs := do
  let out := dir ++ "/answer"
  match ← (IO.FS.removeFile out).toBaseIO with
  | .ok () =>
    pure ()
  | .error (.noFileOrDirectory ..) =>
    pure ()
  | .error e =>
    return .unstarted s!"the staged answer could not be removed: {e}"
  let env := ["LANG=C", s!"PATH={(← IO.getEnv "PATH").getD ""}"]
  let deadline := (← IO.monoMsNow) + (secs + backstopSecs) * 1000
  match ← FvdepIO.Git.spawn "curl" ("curl" :: args url cap secs out).toArray env.toArray "" with
  | .error e =>
    return .unstarted (FvdepIO.Spawn.errnoText e)
  | .ok #[pid, o, e] =>
    let pid := pid.toUInt32
    let s ←
      tryCatch (FvdepIO.Git.pump pid #[(o, 0), (e, 1)] deadline 64 4096 {}) fun ex => do
          discard <| FvdepIO.Git.killGroup pid 9
          discard <| FvdepIO.Git.reap pid
          throw ex
    let exit :=
      match ← FvdepIO.Git.reap pid with
      | .ok #[0, c] => some c
      | _ => none
    return .ran exit (s.timedOut || s.over) s.out s.err
  | .ok _ =>
    return .unstarted "curl answered no process"

end FvdepIO.Http
