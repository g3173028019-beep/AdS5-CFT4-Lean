import AdS5CFT4.SUSY.RMultiplet

/-! # Exact annihilators of the highest scalar in the free vector multiplet
On the genuine Λ(ℂ⁴) one-particle space, the chiral flavor polarizations
annihilating e₀∧e₁ span exactly the 0,1 plane. The antichiral covectors
are precisely its annihilator. These statements hold for every physical
spinor momentum, rather than counting a Weyl coefficient zero at one momentum. -/
noncomputable section
namespace AdS5CFT4.SUSY.ScalarShort
open AdS5CFT4.SUSY

def letter (i : Fin 4) : Multiplet := ExteriorAlgebra.ι ℂ (rBasis i)
def topScalar : Multiplet := letter 0 * letter 1

theorem insert_letter (f : Module.Dual ℂ RVector) (i : Fin 4) :
    insert f (letter i)=f (rBasis i) • (1:Multiplet) := by
  change CliffordAlgebra.contractLeft f (CliffordAlgebra.ι _ (rBasis i))=_
  rw [CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one]

theorem insert_scalar (f : Module.Dual ℂ RVector) :
    insert f topScalar=f (rBasis 0) • letter 1-f (rBasis 1) • letter 0 := by
  change CliffordAlgebra.contractLeft f (CliffordAlgebra.ι _ (rBasis 0) * letter 1)=_
  rw [CliffordAlgebra.contractLeft_ι_mul]
  change _ - letter 0*insert f (letter 1)=_
  rw [insert_letter,mul_smul_comm,mul_one]

theorem scalar_nonzero : topScalar≠0 := by
  have h : insert (rCovector 1) (insert (rCovector 0) topScalar)=1 := by
    simp [insert_scalar,rPairing,insert_letter]
  intro hz; rw [hz,map_zero,map_zero] at h; exact zero_ne_one h

theorem exact_contraction (f : Module.Dual ℂ RVector) :
    insert f topScalar=0 ↔ f (rBasis 0)=0 ∧ f (rBasis 1)=0 := by
  rw [insert_scalar]; constructor
  · intro h
    have e1 := congrArg (insert (rCovector 1)) h
    have e0 := congrArg (insert (rCovector 0)) h
    simp only [map_sub,map_smul,map_zero,insert_letter,rPairing] at e0 e1
    simpa using And.intro (by simpa using e1 : f (rBasis 0)=0) (by simpa using e0 : f (rBasis 1)=0)
  · rintro ⟨h,g⟩; simp [h,g]

private theorem double_wedge (v : RVector) (ψ : Multiplet) : wedge v (wedge v ψ)=0 := by
  simp only [wedge,← mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]

private theorem zeros01 : wedge (rBasis 0) topScalar=0 ∧ wedge (rBasis 1) topScalar=0 := by
  have form : topScalar=wedge (rBasis 0) (wedge (rBasis 1) 1) := by simp [topScalar,letter,wedge]
  rw [form,double_wedge]
  have h:=wedge_wedge (rBasis 1) (rBasis 0) (wedge (rBasis 1) 1)
  simpa [double_wedge,wedge,ExteriorAlgebra.ι_sq_zero] using h

theorem exact_creation (v : RVector) : wedge v topScalar=0 ↔ v 2=0 ∧ v 3=0 := by
  constructor
  · intro h
    have part (a : Fin 4) (hz : rCovector a (rBasis 0)=0 ∧ rCovector a (rBasis 1)=0) : v a=0 := by
      have hd := (exact_contraction (rCovector a)).2 hz
      have w:=wedge_insert v (rCovector a) topScalar
      rw [h,hd,map_zero,show wedge v 0=0 by simp [wedge],zero_add] at w
      exact (smul_eq_zero.mp w.symm).resolve_right scalar_nonzero
    exact ⟨part 2 (by simp [rPairing]),part 3 (by simp [rPairing])⟩
  · rintro ⟨h2,h3⟩
    have hv : v=v 0 • rBasis 0+v 1 • rBasis 1 := by
      funext i; fin_cases i <;> simp [rBasis,Pi.single_apply,h2,h3]
    rw [hv]
    change ExteriorAlgebra.ι ℂ _ * topScalar=0
    rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc]
    change v 0 • wedge (rBasis 0) topScalar+v 1 • wedge (rBasis 1) topScalar=0
    simp [zeros01.1,zeros01.2]

theorem chiral_flavor (a : Fin 4) :
    (∀ u : Weyl, ∀ α, q u α a topScalar=0) ↔ a=0 ∨ a=1 := by
  have iff : (∀ u : Weyl, ∀ α, q u α a topScalar=0) ↔ wedge (rBasis a) topScalar=0 := by
    constructor
    · intro h; simpa [q] using h (fun _ ↦ 1) 0
    · intro h u α; simp [q,h]
  rw [iff,exact_creation]
  fin_cases a <;> simp [rBasis,Pi.single_apply]

theorem antichiral_flavor (a : Fin 4) :
    (∀ u : Weyl, ∀ α, qbar u α a topScalar=0) ↔ a=2 ∨ a=3 := by
  have iff : (∀ u : Weyl, ∀ α, qbar u α a topScalar=0) ↔ insert (rCovector a) topScalar=0 := by
    constructor
    · intro h; simpa [qbar] using h (fun _ ↦ 1) 0
    · intro h u α; simp [qbar,h]
  rw [iff,exact_contraction]
  fin_cases a <;> simp [rPairing]

#print axioms exact_contraction
#print axioms exact_creation
#print axioms antichiral_flavor
end AdS5CFT4.SUSY.ScalarShort
