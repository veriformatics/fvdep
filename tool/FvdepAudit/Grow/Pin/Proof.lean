import FvdepAudit.Grow.Pin.Spec
import FvdepAudit.Grow.Rank.Proof

/-! `GrowPinClaims` (contract `docs/contracts/U13-growth.md` S1, S3–S7, A2, G1, G2, G4, I1, I5): the
literals + small readings the growth plans' relations share with the shipped code = their values +
meanings written apart. -/

namespace FvdepAudit.Grow.Pin.Proof

open FvdepCore FvdepCore.Grow
open FvdepAudit.Grow.Pin.Spec

/-- C2 + C5 (`refusalExact`): a refusal = its lines on stderr alone, its exit; 2 unless named. -/
theorem refusal_exact (ls : List String) (c : UInt32) :
    refusal ls c = ⟨[], ls, c, []⟩ ∧ refusal ls = ⟨[], ls, 2, []⟩ := ⟨rfl, rfl⟩

/-- S1 + S3 + S4 + S5 + A2 (`statePins`): the default root, the state lock's path, the empty state,
the default settings, a commit's default options. -/
theorem state_pins :
    defaultRoot = "/srv/data/fvdep/growth" ∧
      (∀ r : String, lockPath r = r ++ "/.fvdep-grow.lock") ∧
      State.empty = ⟨[], 1, 1, [], none⟩ ∧
      Config.defaults = ⟨480, 240, 24, 768, 1024, 200, 50⟩ ∧
      ({} : Guard).floor = none ∧ ({} : Guard).sweep = false :=
  ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

/-- S4–S6, K1, G1 (`capsExact`): the reads' caps, the refs phase's output caps, a git run's
time. -/
theorem caps_exact :
    stateCap = 16777216 ∧
      configCap = 65536 ∧
      rankingCap = 16777216 ∧
      Rank.fileCap = 1048576 ∧ refCap = 16777216 ∧ updateCap = 4096 ∧ Base.secs = 60 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- G1 (`refArgsExact`): the refs phase's three argvs after G1's options. -/
theorem ref_args_exact (name oid : String) :
    refListArgs name =
        ["for-each-ref", "--format=%(objectname) %(refname)", "--end-of-options", name] ∧
      refDeleteArgs name oid = ["update-ref", "--no-deref", "-d", "--end-of-options", name, oid] ∧
      refCreateArgs name oid =
        ["update-ref", "--no-deref", "--end-of-options", name, oid,
          "0000000000000000000000000000000000000000"] :=
  ⟨rfl, rfl, by simp [refCreateArgs, zeroOid]⟩

/-- G1 (`gitCallExact`): the growth repository's path, G1's options before a subcommand, G1's
environment. -/
theorem git_call_exact :
    (∀ root : String, Base.repo root = root ++ "/repo.git") ∧
      (∀ (root : String) (sub : List String),
        Base.args root sub =
          ["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ (root ++ "/repo.git")] ++ sub) ∧
      ∀ (repo : String) (path : Option String),
        Base.env repo path =
          Library.gitEnv repo repo path none none ++ ["GIT_NO_REPLACE_OBJECTS=1"] :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- G1 (`endedExact`): a git run counts as ended exactly when it ended by itself within its time +
output bounds, with its exit, stdout + stderr. -/
theorem ended_exact (o : GitObs) (n : Nat) (out err : ByteArray) :
    Base.ended o = .ok (n, out, err) ↔ o = .ran (some n) false out false err := by
  rcases o with why | ⟨exit, timedOut, out', over, err'⟩
  · simp [Base.ended]
  · cases timedOut <;> cases over <;> cases exit <;> simp [Base.ended]

theorem hex_iff (x : UInt8) :
    Library.isHexByte x = true ↔ 48 ≤ x.toNat ∧ x.toNat ≤ 57 ∨ 97 ≤ x.toNat ∧ x.toNat ≤ 102 := by
  simp [Library.isHexByte, UInt8.le_iff_toNat_le]

/-- G2 (`commitLineExact`): `rev-parse`'s stdout is read as the commit `s` exactly when it is `s`'s
40 lowercase hexadecimal digits + LF. -/
theorem commit_line_exact (b : ByteArray) (s : String) :
    Base.commitLine b = some s ↔ CommitLineS b s := by
  unfold Base.commitLine CommitLineS
  generalize b.data.toList = l
  constructor
  · intro h
    split at h
    · rename_i rest hr
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
        exact
          ⟨rest.reverse, by simpa using hc.1, fun x hx =>
            (hex_iff x).mp (hc.2 x (by simpa using hx)), by simpa using congrArg List.reverse hr,
            (Option.some.inj h).symm⟩
      · cases h
    · cases h
  · rintro ⟨hex, hl, hx, rfl, rfl⟩
    have hr : (hex ++ [10]).reverse = 10 :: hex.reverse := by simp
    have hc : (hex.reverse.length == 40 && hex.reverse.all Library.isHexByte) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨by simpa using hl, fun x hm => (hex_iff x).mpr (hx x (by simpa using hm))⟩
    rw [hr]
    show
      (if (hex.reverse.length == 40 && hex.reverse.all Library.isHexByte) = true then
          some (String.ofList (hex.reverse.reverse.map Library.charOf))
        else none) =
        _
    rw [ite_eq_left hc, List.reverse_reverse]
    rfl

/-- G4 (`refsSeenExact`): a ref listing's run gives refs exactly when it ended by itself with exit 0
+ its stdout reads as them. -/
theorem refs_seen_exact (root : String) (o : GitObs) (rs : List Refs.Ref) :
    Overview.refsSeen root o = .ok rs ↔
      ∃ out err, o = .ran (some 0) false out false err ∧ Refs.read out = some rs := by
  constructor
  · intro h
    unfold Overview.refsSeen at h
    split at h
    · cases h
    · rename_i out err he
      split at h
      · rename_i rs' hr
        cases h
        exact ⟨out, err, (ended_exact _ _ _ _).mp he, hr⟩
      · cases h
    · cases h
  · rintro ⟨out, err, rfl, hr⟩
    simp only [Overview.refsSeen, Base.ended, Bool.false_eq_true, ↓reduceIte, hr]

theorem index_path (cs : List Char) : Registry.indexDir cs ++ cs = indexPathS cs := by
  match cs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | a :: b :: c :: d :: rest => simp [Registry.indexDir, indexPathS]

theorem registry_url (r : Req) : Registry.url r = urlS r := by
  obtain ⟨e, p, v⟩ := r
  have hf :
    (fun c : Char => if c == '/' then ['%', '2', 'f'] else [c]) = fun c =>
      if c = '/' then ['%', '2', 'f'] else [c] := by
    funext c
    simp only [beq_iff_eq]
  cases e with
  | npm =>
    unfold Registry.url Registry.origin Rank.transport urlS originS
    dsimp only
    rw [hf]
    cases v <;> rfl
  | crates =>
    unfold Registry.url Registry.origin urlS originS
    dsimp only
    rw [index_path]
  | pypi =>
    unfold Registry.url Registry.origin urlS originS
    cases v <;> simp

/-- I1 + I2 + I3 + I5 (`registryUrlExact`): each ecosystem's registry + archive origins (I3's guard
on a package archive's URL compares with the latter), the archive's stored name, a registry
request's URL = `urlS`, an archive's identity = `identityS`. -/
theorem registry_url_exact :
    (∀ e, Registry.origin e = originS e) ∧
      (∀ e, Registry.archiveOrigin e = archiveOriginS e) ∧
      (∀ e, Registry.file e = fileS e) ∧
      (∀ r : Req, Registry.url r = urlS r) ∧
      ∀ (sha sha512 : ByteArray → String) (e : Text.Eco) (b : ByteArray),
        Registry.identity sha sha512 e b = identityS sha sha512 e b :=
  ⟨fun e => by cases e <;> rfl, fun e => by cases e <;> rfl, fun e => by cases e <;> rfl,
    registry_url, fun _ _ e _ => by cases e <;> rfl⟩

end FvdepAudit.Grow.Pin.Proof
