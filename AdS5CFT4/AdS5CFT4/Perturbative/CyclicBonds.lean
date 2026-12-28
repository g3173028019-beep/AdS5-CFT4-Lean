import AdS5CFT4.Perturbative.PlanarReduction

/-! # Direct cyclic nearest-neighbor action, including the wraparound bond

The ordered pair-cut operator previously derived from matrix derivatives is
identified with a literal scan that swaps neighboring slots of a trace. This
makes trace-word spectra computable without declaring an unrelated spin chain.
-/
namespace AdS5CFT4.Perturbative
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

noncomputable def orientedFrom (f g : Bool) (u v : Word) : Pol ι R :=
  ((cuts f v).map fun c => nextBond g (c.2 ++ (u ++ c.1))).sum

theorem oriented_step (f g x : Bool) (u v : Word) :
    (orientedFrom f g u (x::v) : Pol ι R) =
      (if x = f then nextBond g (v++u) else 0) + orientedFrom f g (u++[x]) v := by
  by_cases h : x=f <;> simp [orientedFrom,cuts,h,List.sum_append,Function.comp_def,List.append_assoc]

/-- Output before cycling the word to the next position. For an X-X or Z-Z pair
this is literally Tr(W)-Tr(W); disallow a spurious self-bond on a single letter. -/
noncomputable def localBond (x : Bool) : Word → Pol ι R
  | [] => 0
  | y::v => obs (x::y::v) - obs (y::x::v)

noncomputable def scan (u : Word) : Word → Pol ι R
  | [] => 0
  | x::v => localBond x (v++u) + scan (u++[x]) v

theorem local_orientation (x : Bool) (w : Word) :
    ((if x=false then nextBond true w else 0) - (if x=true then nextBond false w else 0) : Pol ι R) =
      localBond x w := by
  cases x <;> cases w with
  | nil => simp [nextBond,localBond]
  | cons y v => cases y <;> simp [nextBond,localBond,outSign]

theorem oriented_difference (u v : Word) :
    (orientedFrom false true u v : Pol ι R) - orientedFrom true false u v = scan u v := by
  induction v generalizing u with
  | nil => simp [orientedFrom,cuts,scan]
  | cons x v ih =>
    rw [oriented_step,oriented_step,scan, ←ih]
    have h := local_orientation (ι:=ι) (R:=R) x (v++u)
    rw [←h]
    ring

theorem planarH_scan (w : Word) : (planarH w : Pol ι R) = scan [] w := by
  simpa [orientedFrom,bonds,planarH] using (oriented_difference (ι:=ι) (R:=R) [] w)

theorem scan_run (u : Word) (n : ℕ) (x : Bool) (v : Word) :
    (scan u (List.replicate (n+1) x ++ v) : Pol ι R) =
      scan (u++List.replicate n x) (x::v) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    change scan u (x :: (List.replicate (n+1) x ++ v)) = _
    rw [scan]
    have h : (localBond x ((List.replicate (n+1) x ++ v)++u) : Pol ι R) = 0 := by
      simp [List.replicate_succ,localBond]
    rw [h,zero_add,ih]
    simp [List.replicate_succ,List.append_assoc]

end AdS5CFT4.Perturbative
#print axioms AdS5CFT4.Perturbative.planarH_scan
