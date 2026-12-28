import AdS5CFT4.SUSY.PPWaveKSEGeneralMass
/-! Actual general constant B Cartan coefficients. The
projective mass deformation changes only e⁺ and its
actual exterior derivative; no RR deformation is fitted. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators
def generalEP(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(X:Tangent):ℝ:=X.v+(1/2:ℝ)*profile B x*X.u
def generalOmega(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(i:Trans)(X:Tangent):ℝ:=Bx B x i*X.u
theorem generalEP_deriv(B:Matrix Trans Trans ℝ)(sym:∀i j,B i j=B j i)(x:Trans→ℝ)(X Y:Tangent):
 HasDerivAt (fun t=>generalEP B (shift x X t) Y) ((∑i,Bx B x i*X.z i)*Y.u) 0:=by
 unfold generalEP shift
 have H:=((profile_deriv B sym x X.z).const_mul (1/2:ℝ)).mul_const Y.u
 convert H.const_add Y.v using 1
 ring
def generalDE(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(X Y:Tangent):ℝ:=
 (∑i,Bx B x i*X.z i)*Y.u-(∑i,Bx B x i*Y.z i)*X.u
theorem general_torsion_plus(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(X Y:Tangent):
 generalDE B x X Y+∑i,(generalOmega B x i X*et i Y-generalOmega B x i Y*et i X)=0:=by
 unfold generalDE generalOmega et
 rw [Finset.sum_sub_distrib]
 simp_rw [show ∀i:Trans,Bx B x i*X.u*Y.z i=X.u*(Bx B x i*Y.z i) by intro i;ring,
  show ∀i:Trans,Bx B x i*Y.u*X.z i=Y.u*(Bx B x i*X.z i) by intro i;ring,
  ←Finset.mul_sum]
 ring
theorem general_torsion_trans(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(i:Trans)(X Y:Tangent):
 (-generalOmega B x i X)*em Y-(-generalOmega B x i Y)*em X=0:=by
 unfold generalOmega em
 ring
def generalCartan(B:Matrix Trans Trans ℝ)(x:Trans→ℝ)(X:Tangent):M32:=
 (1/4:ℂ) • ∑i,((generalOmega B x i X:ℂ) • (Lplus*Tr i)+
 ((-generalOmega B x i X:ℝ):ℂ) • (Tr i*Lplus))
theorem actual_general_time(B:Matrix Trans Trans ℝ)(x:Trans→ℝ):
 generalCartan B x ⟨1,0,0⟩=genGrav B x:=by
 unfold generalCartan generalOmega genGrav K
 simp_rw [show ∀i:Trans,Tr i*Lplus= -(Lplus*Tr i) by intro i;rw [plus_tr i,neg_neg]]
 push_cast
 simp only [mul_one,smul_neg,neg_smul,neg_neg,Finset.smul_sum,smul_add,smul_smul]
 apply Finset.sum_congr rfl;intro i hi
 module
#print axioms generalEP_deriv
#print axioms general_torsion_plus
#print axioms actual_general_time
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
