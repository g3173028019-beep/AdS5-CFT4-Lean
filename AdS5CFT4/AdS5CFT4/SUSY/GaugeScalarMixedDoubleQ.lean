import AdS5CFT4.SUSY.GaugeScalarMixedQ
import AdS5CFT4.SUSY.StressDoubletonSeed
/-! The actual graded two-letter Poincare coproduct
on the noncommuting finite-color source sector. -/
noncomputable section
namespace AdS5CFT4.SUSY.GaugeScalarMixed
open Singleton Finset
open Singleton.Stress (oddTwo oddTwo_read)
open Singleton.IndexDifferential (parityOp parity_read)
open scoped TensorProduct
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
def zOcc:Occupation:=(0,{2,3})
def uOcc:Occupation:=(aStep 0,{2})
def vOcc:Occupation:=(aStep 0,{3})
def fieldOcc:Occupation:=(aStep 0+aStep 0,∅)
def ε:ℂ:=fermSign 2 {3}
lemma eps_sq:ε*ε=1:=by
 rcases (fermSign_absent 2 {3} (by decide)).1 with H|H<;>simp [ε,H]
lemma z_basis:Zletter=ε • basis zOcc:=by
 have H: clet 2*clet 3=ε • oneParticleBasis ({2,3}:Finset (Fin 4)):=by
  simpa [clet,ε,exterior_singleton,wedge] using (fermSign_absent 2 {3} (by decide)).2
 rw [Zletter,H,TensorProduct.tmul_smul,zOcc,basis_read,monomial_zero',C_1]
lemma u_basis:Uletter=basis uOcc:=by
 rw [uOcc,basis_read,exterior_singleton]
 rfl
lemma v_basis:Vletter=basis vOcc:=by
 rw [vOcc,basis_read,exterior_singleton]
 rfl
lemma f_basis:Fletter=basis fieldOcc:=by
 rw [fieldOcc,basis_read]
 have H:oneParticleBasis (∅:Finset (Fin 4))=1:=by
  let s:Set.powersetCard (Fin 4) 0:=⟨∅,by simp⟩
  change oneParticleBasis s=_
  unfold oneParticleBasis
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  exact ExteriorAlgebra.ιMulti_zero_apply _
 rw [H,Fletter,aa,X,monomial_mul_monomial,one_mul,aStep]
lemma z_even:parityOp Zletter=Zletter:=by
 rw [z_basis,map_smul,parity_read]
 have C:zOcc.2.card=2:=by decide
 rw [C];norm_num [neg_one_smul]
lemma v_odd:parityOp Vletter= -Vletter:=by
 rw [v_basis,parity_read]
 have C:vOcc.2.card=1:=by decide
 rw [C,pow_one];exact neg_one_smul ℂ (basis vOcc : Fock)
theorem actual_two_Q:
 oddTwo (Q 0 3) (oddTwo (Q 0 2) (Zletter ⊗ₜ[ℂ] Zletter))=
   Fletter ⊗ₜ[ℂ] Zletter+Vletter ⊗ₜ[ℂ] Uletter-
   Uletter ⊗ₜ[ℂ] Vletter+Zletter ⊗ₜ[ℂ] Fletter:=by
 rw [oddTwo_read,q2_Z,z_even,map_add,oddTwo_read,oddTwo_read,q3_V,v_odd,q3_Z,z_even]
 simp only [TensorProduct.neg_tmul,TensorProduct.tmul_neg,neg_neg,sub_eq_add_neg]
 abel
#print axioms z_basis
#print axioms f_basis
#print axioms actual_two_Q
end AdS5CFT4.SUSY.GaugeScalarMixed
