import AdS5CFT4.Protected.RS5EuclideanAlgebra

/-! Selected canonical first-order Euclidean RS boundary variation.
The exterior normal is minus the radial coframe direction at z=ε.
Barred spinors are independent Euclidean linear covectors; no extra
factor of two is inferred from a scalar second-order action. The
normalization K is the coefficient of the unsymmetrized first-order
kinetic term, with IIB reduction/source convention kept explicit. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.SUSY.SchurKK Matrix Finset
open scoped BigOperators
abbrev DualV:=V→ₗ[ℂ]ℂ
abbrev DualVS:=I→DualV
def pairing(b:DualVS)(v:VS):ℂ:=∑a:I,b a (v a)
def radialPair(b:DualVS)(v:VS):ℂ:=∑a:I,b a (Γ 0 *ᵥv a)
def chiral(p:ℂ)(v:VS):VS:=fun a=>Pr p *ᵥv a
lemma radial_square(v:V):Γ 0 *ᵥ(Γ 0 *ᵥv)=v:=by rw [Matrix.mulVec_mulVec,gamma_square,Matrix.one_mulVec]
lemma split_chiral(v:VS)(a:I):v a=chiral 1 v a+chiral (-1) v a:=by
  unfold chiral Pr
  simp only [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,one_smul,neg_one_smul,Matrix.neg_mulVec]
  module
lemma radial_chiral(p:ℂ)(hp:p=1∨p= -1)(v:VS)(a:I):Γ 0 *ᵥchiral p v a=p • chiral p v a:=by
  unfold chiral Pr
  simp only [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,radial_square]
  rcases hp with h|h <;>rw [h] <;>module
lemma radial_pair_split(b:DualVS)(v:VS):radialPair b v=pairing b (chiral 1 v)-pairing b (chiral (-1) v):=by
  unfold radialPair pairing
  simp_rw [←sum_sub_distrib]
  apply sum_congr rfl;intro a ha
  have E:Γ 0 *ᵥv a=chiral 1 v a-chiral (-1) v a:=by
    conv_lhs=>arg 2;rw [split_chiral v a]
    rw [Matrix.mulVec_add,radial_chiral 1 (Or.inl rfl),radial_chiral (-1) (Or.inr rfl),one_smul,neg_one_smul,sub_eq_add_neg]
  rw [E,map_sub]
/-- Actual unsymmetrized first-order flux evaluated on a
source variation (here any γ-traceless δv with δv₀=0). -/
theorem original_flux(K:ℂ)(b:DualVS)(v:VS)(h0:v 0=0)(hT:traceSpin v=0)(b0:b 0=0):
    -K*(∑a:I,b a (∑c:I,gamma3 a 0 c *ᵥv c))= -K*radialPair b v:=by
  unfold radialPair
  apply congrArg (fun q:ℂ=> -K*q)
  apply sum_congr rfl;intro a ha
  by_cases E:a=0
  · subst a;rw [b0];simp
  · rw [boundary_flux_row a E v h0 hT]
/-- Boundary term K〈b,v₊〉. Linear variations, rather than a radial
second derivative, cancel the free δv₊ slot and leave only sources. -/
def boundaryAction(K:ℂ)(b:DualVS)(v:VS):ℂ:=K*pairing b (chiral 1 v)
lemma pair_add_left(b db:DualVS)(v:VS):pairing (b+db) v=pairing b v+pairing db v:=by unfold pairing;simp [Pi.add_apply,LinearMap.add_apply,sum_add_distrib]
lemma pair_add_right(b:DualVS)(v dv:VS):pairing b (v+dv)=pairing b v+pairing b dv:=by unfold pairing;simp [Pi.add_apply,map_add,sum_add_distrib]
lemma pair_smul_left(t:ℂ)(b:DualVS)(v:VS):pairing (t • b) v=t*pairing b v:=by
  unfold pairing;simp only [Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,←mul_sum]
lemma pair_smul_right(t:ℂ)(b:DualVS)(v:VS):pairing b (t • v)=t*pairing b v:=by
  unfold pairing;simp only [Pi.smul_apply,map_smul,smul_eq_mul,←mul_sum]
lemma chiral_add(p:ℂ)(v dv:VS):chiral p (v+dv)=chiral p v+chiral p dv:=by ext a j;simp [chiral,Pi.add_apply,Matrix.mulVec_add]
lemma chiral_smul(p t:ℂ)(v:VS):chiral p (t • v)=t • chiral p v:=by ext a j;simp [chiral,Pi.smul_apply,Matrix.mulVec_smul]
theorem actual_boundary_variation_polynomial(K t:ℂ)(b db:DualVS)(v dv:VS):
    boundaryAction K (b+t • db) (v+t • dv)=boundaryAction K b v+
      t*(K*pairing db (chiral 1 v)+K*pairing b (chiral 1 dv))+t^2*boundaryAction K db dv:=by
  unfold boundaryAction
  rw [chiral_add,chiral_smul,pair_add_left,pair_add_right,pair_add_right,pair_smul_left,pair_smul_left,pair_smul_right,pair_smul_right]
  ring
theorem canonical_source_variation(K:ℂ)(b db:DualVS)(v dv:VS):
    -K*radialPair b dv+(K*pairing db (chiral 1 v)+K*pairing b (chiral 1 dv))=
       K*pairing db (chiral 1 v)+K*pairing b (chiral (-1) dv):=by
  rw [radial_pair_split];ring
#print axioms original_flux
#print axioms actual_boundary_variation_polynomial
#print axioms canonical_source_variation
end AdS5CFT4.Protected.RS5
