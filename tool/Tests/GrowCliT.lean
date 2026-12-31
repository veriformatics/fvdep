import FvdepCore.Grow.Cli

/-! ## U13 C1 + S1 + Q2–Q4 + A2: `fvdep-grow`'s command line, root, queue + commit step -/

namespace GrowCliT

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Cli

def cases : List (String × (Unit → Bool)) :=
  [("grow cli: C1 — each command's exact form parses to its command", fun _ =>
      parse ["queue", "add", "npm:a"] == some (.queueAdd "npm:a") &&
        parse ["queue", "remove", "npm:@s/n@1.2#v"] == some (.queueRemove "npm:@s/n@1.2#v") &&
        parse ["queue", "list"] == some (.queueList false) &&
        parse ["queue", "list", "--json"] == some (.queueList true) &&
        parse ["rank"] == some (.rank none) &&
        parse ["rank", "--candidates", "c.txt"] == some (.rank (some "c.txt")) &&
        parse ["next"] == some (.next false) &&
        parse ["next", "--json"] == some (.next true) &&
        parse ["start"] == some .start &&
        parse ["input", "3", "https://example.org/x"] == some (.input 3 "https://example.org/x") &&
        parse ["admit", "2147483648"] == some (.admit 2147483648) &&
        parse ["finish", "1", "--decline", "out of scope"] ==
          some (.finish 1 .decline "out of scope") &&
        parse ["finish", "1", "--abandon", "more time"] == some (.finish 1 .abandon "more time") &&
        parse ["attach", "7"] == some (.attach 7) &&
        parse ["status"] == some (.status false) &&
        parse ["status", "--json"] == some (.status true)),
    ("grow cli: C1 — anything else is no command (tester-16's malformed lines + targets)", fun _ =>
      [[], ["not-a-command"], ["start", "--json"], ["--json", "status"],
            ["status", "--json", "--json"], ["finish", "1", "--abandon", "x", "--decline", "y"],
            ["queue", "list", "extra"], ["rank", "--candidates"],
            ["rank", "--candidates", "a", "--candidates", "b"], ["rank", "--candidates", ""],
            ["rank", "--candidates", "-x"], ["rank", "--candidates", "--help"], ["admit", "0"],
            ["attach", "01"], ["input", "+1", "https://example.invalid/x"],
            ["input", "1", "http://x/y"], ["admit", "2147483649"], ["finish", "1", "--decline", ""],
            ["finish", "1", "--decline", String.ofList (List.replicate 513 'é')],
            ["finish", "1", "--decline", "test" ++ String.singleton (Char.ofNat 0x85)],
            ["queue", "add", "gem:a@1"], ["queue", "add", "npm:@s"], ["queue", "add", "npm:a b"],
            ["queue", "add", "npm:a@"], ["queue", "add", "npm:a#v@1"], ["--version", "x"],
            ["help", "queue"]].all
        fun a => parse a == none),
    ("grow cli: C1 — <n> = a canonical decimal from 1 to 2^31", fun _ =>
      attemptArg "1" == some 1 && attemptArg "2147483648" == some 2147483648 &&
        ["0", "01", "+1", "-1", "", "2147483649", "1 ", "1e3", "٣"].all (attemptArg · == none)),
    ("grow cli: C1 — --version names fvdep's version; the help on stdout, exit 0", fun _ =>
      fixed ["--version"] == ⟨[s!"fvdep-grow {Fvdep.version}"], [], 0, []⟩ &&
        fixed ["--help"] == ⟨help, [], 0, []⟩ &&
        fixed ["help"] == ⟨help, [], 0, []⟩ &&
        ["queue", "rank", "next", "start", "input", "admit", "finish", "attach", "status"].all
          fun c =>
          match fixed [c, "--help"] with
          | ⟨out, [], 0, []⟩ => !out.isEmpty && out.head?.any (·.startsWith "Usage: fvdep-grow")
          | _ => false),
    ("grow cli: C1 — a usage refusal = one stderr line, stdout empty, exit 2; a queue line's " ++
        "names the ecosystems",
      fun _ =>
      [[], ["bogus"], ["queue", "add", "gem:a@1"], ["admit", "0"], ["bogus", "--help"],
              ["help", "--help"]].all
          (fun a =>
            match fixed a with
            | ⟨[], [l], 2, _⟩ => l.startsWith "Usage: " && !l.contains '\n'
            | _ => false) &&
        ((fixed ["queue", "add", "gem:a@1"]).err.head?.any fun l =>
          (l.splitOn "ecosystems: npm, crates, pypi").length > 1))]

end GrowCliT
