import AdS5CFT4.Perturbative.BMNSpectralBasis
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Exact characteristic polynomial and all literal cyclic words -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Module Matrix
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem all_background (w : Word) (h : w.count false=0) : w=zs w.length := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    cases f
    · simp at h
    · simp at h
      simpa [zs_succ] using congrArg (List.cons true) (ih h)

theorem one_impurity_word (w : Word) (h : w.count false=1) :
    ∃ r s,w=zs r++(false::zs s) := by
  induction w with
  | nil => simp at h
  | cons f w ih =>
    cases f
    · have hw : w.count false=0 := by simpa using h
      exact ⟨0,w.length,by simpa using congrArg (List.cons false) (all_background w hw)⟩
    · obtain ⟨r,s,e⟩ := ih (by simpa using h)
      exact ⟨r+1,s,by rw [e,zs_succ];rfl⟩

theorem two_impurity_word (w : Word) (h : w.count false=2) :
    ∃ a r b,w=zs a++twoWord r b := by
  induction w with
  | nil => simp at h
  | cons f w ih =>
    cases f
    · have hw : w.count false=1 := by simpa using h
      obtain ⟨r,b,e⟩ := one_impurity_word w hw
      exact ⟨0,r,b,by rw [e];rfl⟩
    · obtain ⟨a,r,b,e⟩ := ih (by simpa using h)
      exact ⟨a+1,r,b,by rw [e,zs_succ];rfl⟩

theorem actual_traceWord_mem (w : Word) (J : ℕ) (hx : w.count false=2) (hz : w.count true=J) :
    (obs w : Pol ι ℂ) ∈ traceSpace J := by
  obtain ⟨a,r,b,e⟩ := two_impurity_word w hx
  subst w
  have h : a+r+b=J := by simpa [twoWord,zs,List.count_append,Nat.add_assoc] using hz
  rw [observe_wrapped,show b+a=J-r by omega]
  exact any_two_mem J r (by omega)

/-- Matrix entries in the actual spectral basis, not in an auxiliary
unprojected chain. Thus every eigenvalue occurs with multiplicity one. -/
theorem actual_diagonal (c : ThreeColors ι) (J : ℕ) :
    (truePlanarH c J).toMatrix (completeEigenbasis c J) (completeEigenbasis c J)
      = diagonal (eigenE J) := by
  let b := completeEigenbasis c J
  have hb (m : Gap J) : b m=eigenTrace (ι:=ι) J m := by
    apply Subtype.ext
    exact (completeEigenbasis_apply c J m).trans (eigenTrace_coe J m).symm
  have he (m : Gap J) : truePlanarH c J (b m) = eigenE J m • b m := by
    rw [hb]
    exact (eigenTrace_eigen c J m).apply_eq_smul
  change LinearMap.toMatrix b b _ = _
  ext i j
  rw [LinearMap.toMatrix_apply,he,map_smul,Basis.repr_self]
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h]

instance traceSpaceFinite (J : ℕ) : Module.Finite ℂ (traceSpace (ι:=ι) J) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range _)

theorem actual_charpoly (c : ThreeColors ι) (J : ℕ) :
    (truePlanarH c J).charpoly = ∏ m : Gap J, (Polynomial.X-Polynomial.C (eigenE J m)) := by
  rw [←LinearMap.charpoly_toMatrix (f:=truePlanarH c J) (completeEigenbasis c J),actual_diagonal,Matrix.charpoly_diagonal]

end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.actual_traceWord_mem
#print axioms AdS5CFT4.Perturbative.BMN.actual_charpoly
