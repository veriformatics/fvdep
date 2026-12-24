import FvdepAudit.Grow.Run.Spec
import FvdepCore.Grow.Cli

/-! `fvdep-grow`'s command line written apart (contract `docs/contracts/U13-growth.md` C1): the
grammar (`GrowLine`: each command's exact arity + operand forms — `<n>` = `AttemptS`), the lines
outside it (help, `--version`, the one-line usage refusal: `FixedS`). The operand forms' checks
(Q1's target, S4's `<url>` + `<text>`) = the shipped `Text.isTarget`, `Text.isUrl`, `Doc.isText`
(claimed apart: `GrowTextClaims`, U4 C6), a number's canonical spelling = the shipped `Ids.decimal`
(U2's reference recursion, shared by every spec); the help texts = tested presentation. -/

namespace FvdepAudit.Grow.Cli.Spec

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Cli

/-- C1's `<n>`: the canonical decimal (no sign, no leading zero) of a number from 1 to 2^31. -/
def AttemptS (s : String) (n : Nat) : Prop := Ids.decimal n = s.toList ∧ 1 ≤ n ∧ n ≤ 2147483648

/-- Interface §6: a report command's option (`--json`, last). -/
def JsonS (json : Bool) : List String := if json then ["--json"] else []

/-- C1: a well-formed command line — each command's exact words + operands (a candidate file =
nonempty, its first character not `-`). -/
def GrowLine (args : List String) (c : Cmd) : Prop :=
  (∃ t, args = ["queue", "add", t] ∧ Text.isTarget t = true ∧ c = .queueAdd t) ∨
    (∃ t, args = ["queue", "remove", t] ∧ Text.isTarget t = true ∧ c = .queueRemove t) ∨
    (∃ json, args = ["queue", "list"] ++ JsonS json ∧ c = .queueList json) ∨
    (args = ["rank"] ∧ c = .rank none) ∨
    (∃ f x r,
      args = ["rank", "--candidates", f] ∧ f.toList = x :: r ∧ x ≠ '-' ∧ c = .rank (some f)) ∨
    (∃ json, args = ["next"] ++ JsonS json ∧ c = .next json) ∨
    (args = ["start"] ∧ c = .start) ∨
    (∃ s n u, args = ["input", s, u] ∧ AttemptS s n ∧ Text.isUrl u = true ∧ c = .input n u) ∨
    (∃ s n, args = ["admit", s] ∧ AttemptS s n ∧ c = .admit n) ∨
    (∃ s n r,
      args = ["finish", s, "--decline", r] ∧
        AttemptS s n ∧ Doc.isText 1024 r = true ∧ c = .finish n .decline r) ∨
    (∃ s n r,
      args = ["finish", s, "--abandon", r] ∧
        AttemptS s n ∧ Doc.isText 1024 r = true ∧ c = .finish n .abandon r) ∨
    (∃ s n, args = ["attach", s] ∧ AttemptS s n ∧ c = .attach n) ∨
    ∃ json, args = ["status"] ++ JsonS json ∧ c = .status json

/-- C1's commands with a help text (`<command> --help`). -/
def commandWords : List String :=
  ["queue", "rank", "next", "start", "input", "admit", "finish", "attach", "status"]

/-- C1: the lines outside the grammar — `--version` = `fvdep-grow <fvdep's version>`; `--help`,
`help` = the help; `<command> --help` = that command's help (stdout, exit 0); every other line =
one usage line on stderr (its command's forms, `usageLine`: tested presentation), stdout empty,
exit 2. -/
def FixedS (args : List String) (o : Outcome) : Prop :=
  (args = ["--version"] ∧ o = ⟨["fvdep-grow " ++ Fvdep.version], [], 0, []⟩) ∨
    ((args = ["--help"] ∨ args = ["help"]) ∧ o = ⟨help, [], 0, []⟩) ∨
    (∃ c h, args = [c, "--help"] ∧ c ∈ commandWords ∧ commandHelp c = some h ∧ o = ⟨h, [], 0, []⟩) ∨
    args ≠ ["--version"] ∧
      args ≠ ["--help"] ∧
      args ≠ ["help"] ∧
      (∀ c, args = [c, "--help"] → c ∉ commandWords) ∧ o = ⟨[], [usageLine args], 2, []⟩

end FvdepAudit.Grow.Cli.Spec
