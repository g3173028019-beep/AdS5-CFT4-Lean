import AdS5CFT4.SUSY.OnShellScalarShort
import AdS5CFT4.SUSY.ScalarPolarization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Exact odd annihilator for every nonzero decomposable scalar state
The basis calculation for Z is upgraded to an arbitrary two-plane in C⁴ on
the genuine free multiplet.  Chiral flavour vectors fill that two-plane,
antichiral covectors fill its actual annihilator. This is a plane of field
indices; a *source* for these fields pairs by the complementary Pfaffian. -/
noncomputable section
namespace AdS5CFT4.SUSY.Polarized
open ScalarShort
open AdS5CFT4.SUSY.Scalar (FourByFour)

def state (u v : RVector) : Multiplet := ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v
def plane (u v : RVector) : Submodule ℂ RVector := Submodule.span ℂ ({u,v} : Set RVector)

theorem contract_state (f : Module.Dual ℂ RVector) (u v : RVector) :
    insert f (state u v) = ExteriorAlgebra.ι ℂ (f u • v - f v • u) := by
  change CliffordAlgebra.contractLeft f (CliffordAlgebra.ι _ u * CliffordAlgebra.ι _ v) = _
  rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one,
    mul_smul_comm,mul_one,map_sub,map_smul,map_smul]

theorem state_coords (i j : Fin 4) (u v : RVector) :
    insert (rCovector j) (insert (rCovector i) (state u v)) =
      (blade u v i j) • (1:Multiplet) := by
  rw [contract_state]
  change CliffordAlgebra.contractLeft _ (CliffordAlgebra.ι _ _) = _
  rw [CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one]
  change (u i * v j-v i * u j) • (1:Multiplet) = _
  rfl

theorem state_nonzero {u v : RVector} (nz : blade u v≠0) : state u v≠0 := by
  intro hz; apply nz
  ext i j
  have h:=state_coords i j u v
  rw [hz,map_zero,map_zero,eq_comm,smul_eq_zero] at h
  exact h.resolve_right one_ne_zero

theorem plane_annihilator {u v : RVector} (f : Module.Dual ℂ RVector) :
    f ∈ (plane u v).dualAnnihilator ↔ f u = 0 ∧ f v = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    exact ⟨h u (Submodule.subset_span (by simp)),h v (Submodule.subset_span (by simp))⟩
  · rintro ⟨hu,hv⟩ x hx
    obtain ⟨a,b,rfl⟩:=Submodule.mem_span_pair.mp hx
    simp [hu,hv]

theorem all_antichiral {u v : RVector} (nz : blade u v ≠ 0) (f : Module.Dual ℂ RVector) :
    insert f (state u v)=0 ↔ f∈(plane u v).dualAnnihilator := by
  rw [plane_annihilator,contract_state,ExteriorAlgebra.ι_eq_zero_iff]
  constructor
  · intro h
    by_contra bad
    apply nz
    ext i j
    have eqn (i : Fin 4) : f u*v i-f v*u i=0 := congrFun h i
    by_cases hu:f u=0
    · have hv:f v≠0 := fun hv ↦ bad ⟨hu,hv⟩
      apply (mul_left_cancel₀ hv)
      change f v*(u i*v j-v i*u j)=f v*0
      linear_combination (v i)*eqn j-(v j)*eqn i
    · apply (mul_left_cancel₀ hu)
      change f u*(u i*v j-v i*u j)=f u*0
      linear_combination (u i)*eqn j-(u j)*eqn i
  · rintro ⟨h,g⟩; simp [h,g]

theorem all_chiral {u v : RVector} (nz : blade u v ≠ 0) (w : RVector) :
    wedge w (state u v)=0 ↔ w∈plane u v := by
  constructor
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro f hf
    have t:=wedge_insert w f (state u v)
    rw [h,map_zero,(all_antichiral nz f).2 hf,show wedge w 0=0 by simp [wedge],zero_add] at t
    exact (smul_eq_zero.mp t.symm).resolve_right (state_nonzero nz)
  · intro hw
    obtain ⟨a,b,rfl⟩:=Submodule.mem_span_pair.mp hw
    have hu : wedge u (state u v)=0 := by
      simp [wedge,state,← mul_assoc]
    have hv := wedge_wedge v u (ExteriorAlgebra.ι ℂ v)
    have h2 : wedge v (ExteriorAlgebra.ι ℂ v)=0 := ExteriorAlgebra.ι_sq_zero _
    rw [h2,show wedge u 0=0 by simp [wedge],add_zero] at hv
    change wedge v (state u v)=0 at hv
    change ExteriorAlgebra.ι ℂ _ * _=0
    rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc]
    change a • wedge u (state u v) + b • wedge v (state u v)=0
    simp [hu,hv]

#print axioms state_nonzero
#print axioms all_chiral
#print axioms all_antichiral
end AdS5CFT4.SUSY.Polarized
