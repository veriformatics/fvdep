import FvdepAudit.Sandbox.Spec

/-! Proofs of the sandbox claims (contract `docs/contracts/U5-sandbox.md` R1 + R6; statements =
`FvdepLedger.Rows.SandboxClaims`). -/

namespace FvdepAudit.Sandbox.Proof

open FvdepCore.Sandbox FvdepAudit.Sandbox.Spec

theorem parseNat_num (n : Nat) : FvdepCore.Ids.parseNat (num n).toList = some n := by
  simp [num, String.toList_ofList, FvdepCore.Ids.parseNat_decimal]

/-- bwrap reads one operation's arguments back as that operation, then the rest. -/
theorem readOps_render (o : Op) (r : List String) (acc : List Op) :
    readOps (o.render ++ r) acc = readOps r (o :: acc) := by
  cases o <;> simp [Op.render, readOps, parseNat_num]

theorem readOps_flatMap (os : List Op) (r : List String) (acc : List Op) :
    readOps (os.flatMap Op.render ++ r) acc = readOps r (os.reverse ++ acc) := by
  induction os generalizing acc with
  | nil => simp
  | cons o os ih => simp [List.flatMap_cons, List.append_assoc, readOps_render, ih]

/-- R1: bwrap reads `bwrapArgs s` as exactly `ops s`, then the helper + the step's argv verbatim. -/
theorem bwrapArgs_read (s : Spec) : bwrapRead (bwrapArgs s) = some (ops s, helper :: s.argv) := by
  simp [bwrapRead, bwrapArgs, readOps_flatMap, readOps]

theorem filter_const_false {α : Type} (l : List α) : l.filter (fun _ => false) = [] :=
  List.filter_eq_nil_iff.mpr (by simp)

theorem filter_const_true {α : Type} (l : List α) : l.filter (fun _ => true) = l :=
  List.filter_eq_self.mpr (by simp)

/-- R1 (f): the storage the sandbox keeps writable = the two sized tmpfs, at `/fvdep/work` + `/tmp`.
-/
theorem ops_writable (s : Spec) :
    (ops s).filter writableStorage =
      [.sizedTmpfs s.workBytes "/fvdep/work", .sizedTmpfs s.tmpBytes "/tmp"] := by
  simp [ops, isolation, envOps, mounts, finish, writableStorage, List.filter_map, Function.comp_def,
    List.filter_cons, filter_const_false]

/-- R1 (c): the environment operations = clear, then exactly the spec's variables in order. -/
theorem ops_env (s : Spec) :
    (ops s).filter isEnv = .clearenv :: s.env.map fun e => .setenv e.1 e.2 := by
  simp [ops, isolation, envOps, mounts, finish, isEnv, List.filter_map, Function.comp_def,
    List.filter_cons, filter_const_false, filter_const_true]

/-- R1 (f): the operations end with `/` + `/dev` remounted read-only, the cwd + the status
descriptor; no mount follows the remounts. -/
theorem ops_finish (s : Spec) :
    ∃ pre,
      ops s = pre ++ [.remountRo "/", .remountRo "/dev", .chdir "/fvdep/src", .jsonStatusFd 3] ∧
        ∀ o ∈ pre, ∀ d, o ≠ .remountRo d := by
  refine ⟨isolation ++ envOps s ++ mounts s, by simp [ops, finish], ?_⟩
  intro o ho d hod
  subst hod
  simp [isolation, envOps, mounts] at ho

/-- R1: a step's operations open with the isolation — every namespace unshared (no network), no
user namespace inside, death with the parent, a new session, every capability dropped. -/
theorem ops_isolation (s : Spec) :
    ∃ rest : List Op,
      ops s =
        [.unshareAll, .unshareUser, .disableUserns, .dieWithParent, .newSession, .capDropAll] ++
          rest := by
  exact ⟨envOps s ++ mounts s ++ finish, by simp [ops, isolation]⟩

theorem mount_path_layout (m : Mount) : m.path ∈ layout := by cases m <;> simp [Mount.path, layout]

/-- Every destination `o` names lies in the layout. -/
def destOk (o : Op) : Bool := (dest? o).all fun d => decide (d ∈ layout)

/-- R1 (e): every destination an operation names lies in the layout. -/
theorem ops_dest (s : Spec) : ∀ o ∈ ops s, ∀ d, dest? o = some d → d ∈ layout := by
  have h : (ops s).all destOk = true := by
    simp [ops, isolation, envOps, mounts, finish, List.all_append, List.all_map, destOk, dest?,
      layout, Function.comp_def]
    intro _ m _
    cases m <;> simp [Mount.path]
  intro o ho d hd
  have := (List.all_eq_true.mp h) o ho
  simp [destOk, hd] at this
  exact this

/-- R6: the outcome precedence. -/
theorem classify_exact (lines : List StatusLine) (killed : Bool) (e : String) :
    (∀ n, classify lines killed e = .exited n ↔ lines.filterMap exitCodeOf = [n]) ∧
      (classify lines killed e = .protocol ↔ 2 ≤ (lines.filterMap exitCodeOf).length) ∧
      (classify lines killed e = .timedOut ↔ lines.filterMap exitCodeOf = [] ∧ killed = true) ∧
      ∀ d,
        classify lines killed e = .setupFailed d ↔
          lines.filterMap exitCodeOf = [] ∧ killed = false ∧ d = e := by
  unfold classify
  cases h : lines.filterMap exitCodeOf with
  | nil => cases killed <;> simp [eq_comm]
  | cons n t =>
    cases t with
    | nil => simp
    | cons m t => simp

/-- U5 T3 + U7 part B L1 `limitsCheck`. -/
theorem limits_check (l : Limits) : l.check = none ↔ LimitsValid l := by
  unfold Limits.check LimitsValid
  repeat' split
  all_goals simp_all
  all_goals omega

/-! ## U8 C10: the adapter step's arguments -/

/-- U8 C10: bwrap reads `adapterArgs s` as exactly `adapterOps s`, then the helper + its arguments
verbatim. -/
theorem adapterArgs_read (s : AdapterSpec) :
    bwrapRead (adapterArgs s) = some (adapterOps s, helper :: s.argv) := by
  simp [bwrapRead, adapterArgs, readOps_flatMap, readOps]

/-- U8 C10: the adapter step's operations open with R1's isolation — every namespace unshared (no
network), no user namespace inside, death with the parent, a new session, every capability dropped.
-/
theorem adapterOps_isolation (s : AdapterSpec) :
    ∃ rest : List Op,
      adapterOps s =
        [.unshareAll, .unshareUser, .disableUserns, .dieWithParent, .newSession, .capDropAll] ++
          rest := by
  exact
    ⟨adapterEnv s ++ adapterMounts s ++
        [.remountRo "/", .remountRo "/dev", .chdir s.project, .jsonStatusFd 3],
      by simp [adapterOps, isolation]⟩

/-- U8 C10: the adapter step's host binds, in order, all read-only: `/usr`, each `PATH` directory at
its own path, the project at its own path, the staged requests at `/fvdep/in/requests`, the step
helper's directory at `/fvdep/step`. -/
theorem adapterOps_binds (s : AdapterSpec) :
    (adapterOps s).filter isRoBind =
      [.roBind "/usr" "/usr"] ++ s.pathDirs.map (fun d => .roBind d d) ++
        [.roBind s.project s.project, .roBind s.requests "/fvdep/in/requests",
          .roBind s.step "/fvdep/step"] := by
  simp [adapterOps, isolation, adapterEnv, adapterMounts, isRoBind, Mount.path, List.filter_map,
    Function.comp_def, List.filter_cons, filter_const_true]

/-- U8 C10: the storage the adapter step keeps writable = the two sized tmpfs, at `/fvdep/work` +
`/tmp`. -/
theorem adapterOps_writable (s : AdapterSpec) :
    (adapterOps s).filter writableStorage =
      [.sizedTmpfs s.workBytes "/fvdep/work", .sizedTmpfs s.tmpBytes "/tmp"] := by
  simp [adapterOps, isolation, adapterEnv, adapterMounts, writableStorage, List.filter_map,
    Function.comp_def, List.filter_cons, filter_const_false]

/-- U8 C10: the adapter step's environment operations = clear, then `PATH` = the bound directories
+ `HOME` = `/tmp`. -/
theorem adapterOps_env (s : AdapterSpec) :
    (adapterOps s).filter isEnv =
      [.clearenv, .setenv "PATH" (String.intercalate ":" s.pathDirs), .setenv "HOME" "/tmp"] := by
  simp [adapterOps, isolation, adapterEnv, adapterMounts, isEnv, List.filter_map, Function.comp_def,
    List.filter_cons, filter_const_false]

/-- U8 C10: the operations end with `/` + `/dev` remounted read-only, the cwd = the project + the
status descriptor; no remount before them. -/
theorem adapterOps_finish (s : AdapterSpec) :
    ∃ pre,
      adapterOps s = pre ++ [.remountRo "/", .remountRo "/dev", .chdir s.project, .jsonStatusFd 3] ∧
        ∀ o ∈ pre, ∀ d, o ≠ .remountRo d := by
  refine ⟨isolation ++ adapterEnv s ++ adapterMounts s, by simp [adapterOps], ?_⟩
  intro o ho d hod
  subst hod
  simp [isolation, adapterEnv, adapterMounts] at ho

/-- U8 C10: both tmpfs mounts precede every host-path bind but `/usr`'s (a project or `PATH`
directory below `/tmp` stays visible above the private tmpfs). -/
theorem adapterOps_tmpfs_first (s : AdapterSpec) :
    ∃ pre post,
      adapterOps s = pre ++ post ∧
        .sizedTmpfs s.workBytes "/fvdep/work" ∈ pre ∧
        .sizedTmpfs s.tmpBytes "/tmp" ∈ pre ∧
        ∀ o ∈ pre, ∀ a b, o = .roBind a b → a = "/usr" ∧ b = "/usr" := by
  refine
    ⟨isolation ++ adapterEnv s ++
        [.roBind "/usr" "/usr", .symlink "usr/lib" "/lib", .symlink "usr/lib64" "/lib64",
          .symlink "usr/bin" "/bin", .sizedTmpfs s.workBytes "/fvdep/work",
          .sizedTmpfs s.tmpBytes "/tmp"],
      s.pathDirs.map (fun d => .roBind d d) ++
        [.roBind s.project s.project, .roBind s.requests "/fvdep/in/requests",
          .roBind s.step Mount.step.path, .proc "/proc", .dev "/dev"] ++
        [.remountRo "/", .remountRo "/dev", .chdir s.project, .jsonStatusFd 3],
      by simp [adapterOps, adapterMounts], by simp, by simp, ?_⟩
  intro o ho a b hab
  subst hab
  simp [isolation, adapterEnv] at ho
  exact ⟨ho.1, ho.2⟩

end FvdepAudit.Sandbox.Proof
