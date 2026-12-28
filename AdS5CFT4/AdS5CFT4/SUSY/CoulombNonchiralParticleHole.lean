import AdS5CFT4.SUSY.RMultiplet
import AdS5CFT4.SUSY.GrassmannShort

/-! # Actual physical particle-hole meaning of ψ variables

The ψ vacuum is the original chiral scalar e₂∧e₃, not the
positive-helicity empty state. The right two ψ creators are
literal contractions; the left remain exterior multiplication.
The physical SU(4) diagonal phase diag(z,z,z⁻¹,z⁻¹)
acts by z on each such creator and z⁻² on this actual vacuum.
No change of R-representation is postulated.
-/
noncomputable section
namespace AdS5CFT4.SUSY.CoulombNonchiral
open AdS5CFT4.SUSY

def leftSide (a:Fin 4):Prop:=a.val<2
instance (a:Fin 4):Decidable (leftSide a):= by unfold leftSide;infer_instance

def psiVac : Multiplet := Polarized.state (rBasis 2) (rBasis 3)
def psiCreate (a:Fin 4)(p:Multiplet):Multiplet :=
  if leftSide a then wedge (rBasis a) p else insert (rCovector a) p
def psiDestroy (a:Fin 4)(p:Multiplet):Multiplet :=
  if leftSide a then insert (rCovector a) p else wedge (rBasis a) p

theorem actual_creator_CAR (a b:Fin 4)(p:Multiplet):
    psiCreate a (psiCreate b p)+psiCreate b (psiCreate a p)=0 := by
  by_cases ha:leftSide a <;>by_cases hb:leftSide b
  · simp only [psiCreate,ha,hb,if_true]
    exact wedge_wedge _ _ _
  · simp only [psiCreate,ha,hb,if_true,if_false]
    have H:a≠b:=by intro E;subst b;exact hb ha
    rw [wedge_insert,rPairing,if_neg H,zero_smul]
  · simp only [psiCreate,ha,hb,if_true,if_false]
    have H:b≠a:=by intro E;subst a;exact ha hb
    rw [add_comm,wedge_insert,rPairing,if_neg H,zero_smul]
  · simp only [psiCreate,ha,hb,if_false]
    exact insert_insert _ _ _

theorem actual_mixed_CAR(a b:Fin 4)(p:Multiplet):
    psiCreate a (psiDestroy b p)+psiDestroy b (psiCreate a p)=
      if a=b then p else 0 := by
  by_cases ha:leftSide a <;>by_cases hb:leftSide b
  · simp only [psiCreate,psiDestroy,ha,hb,if_true]
    rw [wedge_insert,rPairing]
    split <;>simp
  · simp only [psiCreate,psiDestroy,ha,hb,if_true,if_false]
    have H:a≠b:=by intro E;subst b;exact hb ha
    rw [wedge_wedge,if_neg H]
  · simp only [psiCreate,psiDestroy,ha,hb,if_true,if_false]
    have H:a≠b:=by intro E;subst b;exact ha hb
    rw [insert_insert,if_neg H]
  · simp only [psiCreate,psiDestroy,ha,hb,if_false]
    rw [add_comm,wedge_insert,rPairing]
    by_cases H:a=b
    · simp [H]
    · simp [H,show b≠a from fun e=>H e.symm]

theorem actual_vacuum (a:Fin 4):psiDestroy a psiVac=0 := by
  fin_cases a
  · change insert (rCovector 0) (Polarized.state (rBasis 2) (rBasis 3))=0
    rw [Polarized.contract_state,rPairing,rPairing]
    norm_num
  · change insert (rCovector 1) (Polarized.state (rBasis 2) (rBasis 3))=0
    rw [Polarized.contract_state,rPairing,rPairing]
    norm_num
  · change ExteriorAlgebra.ι ℂ (rBasis 2)*
      (ExteriorAlgebra.ι ℂ (rBasis 2)*ExteriorAlgebra.ι ℂ (rBasis 3))=0
    rw [←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]
  · change ExteriorAlgebra.ι ℂ (rBasis 3)*
      (ExteriorAlgebra.ι ℂ (rBasis 2)*ExteriorAlgebra.ι ℂ (rBasis 3))=0
    have H:ExteriorAlgebra.ι ℂ (rBasis 3)*ExteriorAlgebra.ι ℂ (rBasis 2)=
        -(ExteriorAlgebra.ι ℂ (rBasis 2)*ExteriorAlgebra.ι ℂ (rBasis 3)):=
      add_eq_zero_iff_eq_neg.mp (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) _ _)
    rw [←mul_assoc,H,neg_mul,mul_assoc,ExteriorAlgebra.ι_sq_zero,mul_zero,neg_zero]

theorem actual_positive_photon :
    psiCreate 3 (psiCreate 2 psiVac)=1 := by
  change insert (rCovector 3) (insert (rCovector 2)
    (Polarized.state (rBasis 2) (rBasis 3)))=1
  rw [Polarized.state_coords]
  simp [Polarized.blade,rBasis,Pi.single_apply]

theorem actual_negative_photon :
    psiCreate 0 (psiCreate 1 psiVac)=ExteriorAlgebra.ιMulti ℂ 4 rBasis := by
  change ExteriorAlgebra.ι ℂ (rBasis 0)*(ExteriorAlgebra.ι ℂ (rBasis 1)*
    (ExteriorAlgebra.ι ℂ (rBasis 2)*ExteriorAlgebra.ι ℂ (rBasis 3)))=_
  simp [ExteriorAlgebra.ιMulti_succ_apply,Matrix.vecTail]

theorem nonzero_psiVac : psiVac≠0 := by
  intro H
  have E:=actual_positive_photon
  rw [H] at E
  simp [psiCreate,leftSide] at E

def char (z:ℂ)(a:Fin 4):ℂ:=if leftSide a then z else z⁻¹
def torusVec (z:ℂ):RVector→ₗ[ℂ] RVector where
  toFun w:=fun a=>char z a*w a
  map_add' x y:=by funext a;exact mul_add _ _ _
  map_smul' c w:=by funext a;change char z a*(c*w a)=c*(char z a*w a);ring
def originalPhase (z:ℂ):Multiplet→ₐ[ℂ] Multiplet:=flavorMap (torusVec z)
lemma torus_basis (z:ℂ)(a:Fin 4):torusVec z (rBasis a)=char z a • rBasis a := by
  funext b
  change char z b*(rBasis a b)=char z a*(rBasis a b)
  by_cases H:b=a <;>simp [H,rBasis,Pi.single_apply]
lemma torus_dual (z:ℂ)(a:Fin 4):(rCovector a).comp (torusVec z)=char z a • rCovector a:=by
  ext w
  rfl

theorem actual_psi_phase (z:ℂ)(hz:z≠0)(a:Fin 4)(p:Multiplet):
    originalPhase z (psiCreate a p)=z • psiCreate a (originalPhase z p) := by
  by_cases ha:leftSide a
  · simp only [psiCreate,ha,if_true,originalPhase]
    rw [flavor_wedge,torus_basis]
    simp [char,ha,wedge,smul_mul_assoc]
  · simp only [psiCreate,ha,if_false,originalPhase]
    have K:=flavor_insert (torusVec z) (rCovector a) p
    rw [torus_dual] at K
    simp only [insert,map_smul,LinearMap.smul_apply] at K
    rw [char,if_neg ha] at K
    change flavorMap (torusVec z) (CliffordAlgebra.contractLeft (rCovector a) p)=
      z • CliffordAlgebra.contractLeft (rCovector a) (flavorMap (torusVec z) p)
    rw [K,smul_smul,mul_inv_cancel₀ hz,one_smul]

theorem actual_vacuum_weight(z:ℂ):
    originalPhase z psiVac=(z⁻¹)^2 • psiVac := by
  unfold psiVac Polarized.state originalPhase flavorMap
  rw [map_mul,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,
    torus_basis,torus_basis]
  norm_num [char,leftSide]
  simp [map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,pow_two]

#print axioms actual_mixed_CAR
#print axioms actual_vacuum
#print axioms actual_positive_photon
#print axioms actual_negative_photon
#print axioms actual_psi_phase
#print axioms actual_vacuum_weight
end AdS5CFT4.SUSY.CoulombNonchiral
