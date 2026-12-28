import AdS5CFT4.Protected.IIBMixedVectorCurlNorm
import AdS5CFT4.Protected.IIBMixedVectorKinetic
import AdS5CFT4.Protected.IIBMixedVectorRadial
/-! The actual selected angular curl as a pullback of 2dX₁∧dX₂,
and its independently measured contribution to the 10d kinetic
action. The canonical complex G3 input is −|G|²/(32π G10). -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open InternalTwo Finset Complex Real MeasureTheory
open AdS5CFT4.Moduli.IIB.RR
open scoped BigOperators
def stereoCurl(y:Chart)(i j:Idx):ℂ:=2*((sVel y (coordE i)).2 0*(sVel y (coordE j)).2 1-
 (sVel y (coordE i)).2 1*(sVel y (coordE j)).2 0)
theorem actual_curl_stereo(y:Chart)(i j:Idx):stereoCurl y i j=curlCoeff i j y:=by
 unfold stereoCurl sVel curlCoeff invPower
 rw [chart_den]
 unfold rotation zc
 simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
 push_cast
 fin_cases i <;>fin_cases j <;>norm_num [coordE,skew,δdot,Fin.sum_univ_five] <;>
   field_simp [(den_pos y).ne'] <;>ring
theorem original_stereo_derivative(y:Chart)(i j:Idx)(h:i < j):
 d5 omega y {i,j}=stereoCurl y i j:=by rw [killed_curl y i j h,actual_curl_stereo]
def oneRadiusNorm(L:ℝ):ℝ:=L^3*Kmeasure
def twoRadiusNorm(L:ℝ):ℝ:=L*Fmeasure
theorem original_angular_ratio{L:ℝ}(hL:0<L):
 twoRadiusNorm L=(8/L^2)*oneRadiusNorm L:=by
 unfold twoRadiusNorm oneRadiusNorm
 rw [F_measured,K_measured]
 field_simp [hL.ne'] <;>ring
def mixedKinetic(L G10:ℝ):ℝ:=L^4*oneRadiusNorm L/(32*π*G10)
def mixedMassCoefficient(L G10:ℝ):ℝ:=L^4*twoRadiusNorm L/(32*π*G10)
theorem original_reduced_ratio{L G10:ℝ}(hL:0<L):
 mixedMassCoefficient L G10=(8/L^2)*mixedKinetic L G10:=by
 unfold mixedMassCoefficient mixedKinetic
 rw [original_angular_ratio hL];ring
theorem measured_proca_coefficient{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 mixedKinetic L G10=L^2/(96*π*G5):=by
 have H: G5=G10/(π^3*L^5):=(AdS5CFT4.Moduli.EHZeroMode_iff_newton hL h10 h5).mp eh
 unfold mixedKinetic oneRadiusNorm
 rw [K_measured,H]
 field_simp [h10.ne',hL.ne',Real.pi_ne_zero] <;>ring
theorem positive_proca_coefficient{L G10:ℝ}(hL:0<L)(h10:0<G10):
 0<mixedKinetic L G10:=by
 unfold mixedKinetic oneRadiusNorm
 rw [K_measured];positivity
end AdS5CFT4.Protected.KK.ThreeForm.MixedOne
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.original_stereo_derivative
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.original_reduced_ratio
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.measured_proca_coefficient
#print axioms AdS5CFT4.Protected.KK.ThreeForm.MixedOne.positive_proca_coefficient
