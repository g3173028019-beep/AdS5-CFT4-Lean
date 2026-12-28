import AdS5CFT4.SUSY.SchurKillingAdSDiracMatrix
/-! Actual finite adjoint pairing of Lorentzian Killing-spinor jets. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
open SchurKK SpinBilinear
def aCurrent(u v:V4)(j:Fin 5):ℂ:=pair u v (diracH*gLower j)
lemma bilinear_spinKSE(u v:V4){κ:ℝ}(i j:Fin 5):
 aCurrent (κ • (gLower i *ᵥ u)) v j+aCurrent u (κ • (gLower i *ᵥ v)) j=
 (κ:ℂ)*pair u v (diracH*(gLower j*gLower i-gLower i*gLower j)):=by
 unfold aCurrent
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),
     pair_left_smul,pair_right_smul,left_mul,right_mul]
 rw [show (gLower i)ᴴ*(diracH*gLower j)= -(diracH*gLower i*gLower j) by
   rw [←mul_assoc,lower_adjoint,neg_mul]]
 have E:star (algebraMap ℝ ℂ κ)=algebraMap ℝ ℂ κ:=by
  change star (κ:ℂ)=(κ:ℂ)
  simp
 rw [E]
 rw [show algebraMap ℝ ℂ κ=(κ:ℂ) from rfl]
 simp only [pair_neg,Matrix.mul_sub,pair_sub]
 rw [←mul_assoc,←mul_assoc]
 change (κ:ℂ)*(-pair u v (diracH*gLower i*gLower j))+(κ:ℂ)*pair u v (diracH*gLower j*gLower i)=
  (κ:ℂ)*(pair u v (diracH*gLower j*gLower i)-pair u v (diracH*gLower i*gLower j))
 ring
theorem symmetric_spinKSE(u v:V4)(κ:ℝ)(i j:Fin 5):
 (aCurrent (κ • (gLower i *ᵥ u)) v j+aCurrent u (κ • (gLower i *ᵥ v)) j)+
 (aCurrent (κ • (gLower j *ᵥ u)) v i+aCurrent u (κ • (gLower j *ᵥ v)) i)=0:=by
 rw [bilinear_spinKSE,bilinear_spinKSE]
 simp only [Matrix.mul_sub,pair_sub]
 ring
#print axioms lower_adjoint
#print axioms lower_cliff
#print axioms conn_dirac
#print axioms symmetric_spinKSE
end AdS5CFT4.SUSY.IIBSpin
