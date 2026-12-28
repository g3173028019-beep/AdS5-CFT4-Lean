import AdS5CFT4.SUSY.CompactSU2LadderPhysical
import AdS5CFT4.SUSY.CompactSU2TraceBasis
import AdS5CFT4.SUSY.FullMixedWordOccupations
/-! Literal measured orthogonality of the four radial eigenfamilies:
use the actual positive free Gram and the self-adjoint, injective
occupation observable, including the same-one-loop-energy partners. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

theorem ladder_NB_adjoint:Adj (NB 2) (NB 2):=by
  unfold NB
  apply Adj_sum
  intro p hp
  exact Adj_mul (BC_adjoint p) (Adj_symm (BC_adjoint p))

theorem ladder_NF_adjoint:Adj (NF 2) (NF 2):=by
  unfold NF
  apply Adj_sum
  intro p hp
  exact Adj_mul (FC_adjoint p) (Adj_symm (FC_adjoint p))

theorem ladder_occupation_adjoint:Adj occupation occupation:=by
  unfold occupation
  apply Adj_add _ ladder_NF_adjoint
  intro u v
  simp only [LinearMap.smul_apply,gram_smul_left,gram_smul_right,ladder_NB_adjoint u v]
  norm_num

theorem actual_family_orthogonal(p q:Fin 4×ℕ)(h:p≠q):
    gram (basisFamily p) (basisFamily q)=0:=by
  have H:=ladder_occupation_adjoint (basisFamily p) (basisFamily q)
  change gram (occupation (physicalFamily p.1 p.2)) (physicalFamily q.1 q.2)=
    gram (physicalFamily p.1 p.2) (occupation (physicalFamily q.1 q.2)) at H
  rw [actual_family_charge,actual_family_charge,gram_smul_left,gram_smul_right,star_natCast] at H
  have hd:(charge p.1 p.2:ℂ)≠(charge q.1 q.2:ℂ):=
    fun hq=>h (actual_charge_injective hq)
  have Z:((charge p.1 p.2:ℂ)-(charge q.1 q.2:ℂ))*
      gram (physicalFamily p.1 p.2) (physicalFamily q.1 q.2)=0:=by
    rw [sub_mul,H,sub_self]
  exact (mul_eq_zero.mp Z).resolve_left (sub_ne_zero.mpr hd)

lemma gram_self_real (u:Mix 2):gram u u=((gram u u).re:ℂ):=by
  have H:=congrArg Complex.im (gram_hermitian u u)
  rw [Complex.star_def,Complex.conj_im] at H
  apply Complex.ext
  · simp
  · simp
    linarith

theorem actual_scalarVac_norm:gram scalarVac scalarVac=1:=by
  change gram (Finsupp.single 0 (1:F 2)) (Finsupp.single 0 (1:F 2))=1
  rw [gram_single,if_pos rfl,←FullMixed.empty_fermion_basis 1 2,DerivativeFermion.gram_basis,if_pos rfl]
  simp [bw,DerivativeFermion.packetWeight]

theorem actual_radial_creation_norm:familyNormSq 0 1=6:=by
  rw [actual_family_norm_step]
  have H:familyNormSq 0 0=1:=by
    simpa [familyNormSq,physicalFamily,scalarTower] using congrArg Complex.re actual_scalarVac_norm
  rw [H]
  norm_num [ladderCoeff,seedBosons]

def unitFamily(s:Fin 4)(k:ℕ):Mix 2:=
  ((1/Real.sqrt (familyNormSq s k):ℝ):ℂ) • physicalFamily s k

theorem actual_unit_family_norm(s:Fin 4)(k:ℕ):gram (unitFamily s k) (unitFamily s k)=1:=by
  have hn:=actual_family_norm_pos s k
  have hs:Real.sqrt (familyNormSq s k)≠0:=(Real.sqrt_pos.2 hn).ne'
  unfold unitFamily
  rw [gram_smul_left,gram_smul_right,gram_self_real (physicalFamily s k)]
  simp only [Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul]
  norm_cast
  change (1/Real.sqrt (familyNormSq s k))*(1/Real.sqrt (familyNormSq s k)*familyNormSq s k)=1
  field_simp
  nlinarith [Real.sq_sqrt hn.le]

theorem actual_unit_family_orthogonal(p q:Fin 4×ℕ)(h:p≠q):
    gram (unitFamily p.1 p.2) (unitFamily q.1 q.2)=0:=by
  have H:=actual_family_orthogonal p q h
  change gram (physicalFamily p.1 p.2) (physicalFamily q.1 q.2)=0 at H
  simp only [unitFamily,gram_smul_left,gram_smul_right,H,mul_zero]

#print axioms actual_family_orthogonal
#print axioms actual_radial_creation_norm
#print axioms actual_unit_family_norm
#print axioms actual_unit_family_orthogonal
end AdS5CFT4.SUSY.CompactMixed
