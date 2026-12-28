import AdS5CFT4.SUSY.ConformalSYMMixedBracket
/-! Actual P/S coefficient tensors. The external mixed vector
is affine-linear with Lorentz-skew plus one dilation coefficient;
its internal component is cancelled from the gauge one-form
covariance by the essential conformal scalar correction.
The scalar correction is the same dilation plus a skew SO(6)
rotation in the real six-scalar metric. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin AdS5CFT4.Gauge

lemma internal_sig(a:ScalarLabel):sig10 (intIndex a)=1:=by
 fin_cases a <;>rfl
lemma ext_ne_int(μ:Space)(a:ScalarLabel):extIndex μ≠intIndex a:=by
 intro h
 have E:=congrArg labelEquiv h
 simp [extIndex,intIndex] at E
lemma lower_cliff(i j:I10):lowerGamma i*lowerGamma j+lowerGamma j*lowerGamma i=(2*metric i j) • (1:M32):=by
 calc
  _=(sig10 i*sig10 j) • (g10 i*g10 j+g10 j*g10 i):=by
    simp only [lowerGamma,smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,mul_comm (sig10 j) (sig10 i)]
  _=_:=by
    rw [metric_cliff,smul_smul]
    by_cases h:i=j
    · subst j;rw [sig_sq,one_mul]
    · simp [metric,h]

theorem tensor_sym(s η:V32)(i j:I10):
 mixedTensor s η i j+mixedTensor s η j i=2*metric i j*scaleCoeff s η:=by
 unfold mixedTensor scaleCoeff
 rw [←mul_add,←bil_add,
   show chargeC*lowerGamma i*lowerGamma j+chargeC*lowerGamma j*lowerGamma i=
   chargeC*(lowerGamma i*lowerGamma j+lowerGamma j*lowerGamma i) by noncomm_ring,
   lower_cliff,mul_smul_comm,mul_one,bil_smul]
 ring
lemma vcoeff_lowered(s η:V32)(i:I10)(μ:Space):
 sig10 i*mixedVcoeff s η i μ=mixedTensor s η i (extIndex μ):=by
 unfold mixedVcoeff mixedTensor lowerGamma
 simp only [mul_smul_comm,smul_mul_assoc,smul_smul,bil_smul]
 ring
lemma internal_correction(s η:V32)(i:I10)(a:ScalarLabel):
 scalarCorrectionCoeff s η i a=mixedTensor s η i (intIndex a):=by
 unfold scalarCorrectionCoeff mixedTensor
 rw [show lowerGamma (intIndex a)=g10 (intIndex a) by simp [lowerGamma,internal_sig]]
lemma external_internal_cancel(s η:V32)(μ:Space)(a:ScalarLabel):
 scalarCorrectionCoeff s η (extIndex μ) a= -mixedVcoeff s η (intIndex a) μ:=by
 have H:=tensor_sym s η (extIndex μ) (intIndex a)
 rw [metric,if_neg (ext_ne_int μ a),mul_zero,zero_mul] at H
 rw [←vcoeff_lowered s η (intIndex a) μ,internal_sig,one_mul] at H
 rw [internal_correction]
 linear_combination H

def externalRotation(s η:V32)(μ ν:Space):ℂ:=
 sig10 (extIndex μ)*mixedVcoeff s η (extIndex μ) ν-
 metric (extIndex μ) (extIndex ν)*scaleCoeff s η
theorem external_rotation_skew(s η:V32)(μ ν:Space):
 externalRotation s η μ ν+externalRotation s η ν μ=0:=by
 unfold externalRotation
 rw [vcoeff_lowered,vcoeff_lowered]
 have E:metric (extIndex μ) (extIndex ν)=metric (extIndex ν) (extIndex μ):=by
  unfold metric
  by_cases h:extIndex μ=extIndex ν
  · simp [h]
  · simp [h,Ne.symm h]
 rw [←E]
 have H:=tensor_sym s η (extIndex μ) (extIndex ν)
 linear_combination H

def scalarRotation(s η:V32)(a b:ScalarLabel):ℂ:=
 scalarCorrectionCoeff s η (intIndex a) b-if a=b then scaleCoeff s η else 0
lemma int_metric(a b:ScalarLabel):metric (intIndex a) (intIndex b)=(if a=b then 1 else 0):=by
 unfold metric
 have E:intIndex a=intIndex b↔a=b:=by
  simp [intIndex]
 rw [if_congr E (internal_sig a) rfl]
theorem scalar_rotation_skew(s η:V32)(a b:ScalarLabel):
 scalarRotation s η a b+scalarRotation s η b a=0:=by
 unfold scalarRotation
 rw [internal_correction,internal_correction]
 have H:=tensor_sym s η (intIndex a) (intIndex b)
 rw [int_metric] at H
 by_cases h:a=b
 · subst b;simp at H ⊢;linear_combination H / 2
 · simp [h,Ne.symm h] at H ⊢;exact H

theorem actual_mixed_velocity(s η:V32)(x:Space→ℂ)(i:I10):
 velocity s (confParameter x η) i=∑μ:Space,x μ*mixedVcoeff s η i μ:=by
 unfold velocity vectorBil confParameter
 have E:bil s (confSlash x *ᵥ η) (chargeC*g10 i)=bil s η (chargeC*g10 i*confSlash x):=by
  simp [bil,Matrix.mulVec_mulVec]
 rw [E]
 unfold confSlash mixedVcoeff
 simp only [Finset.mul_sum,mul_smul_comm]
 have H(A:Space→M32):bil s η (∑μ:Space,A μ)=∑μ:Space,bil s η (A μ):=by
  unfold bil;simp [Matrix.sum_mulVec,dotProduct_sum]
 rw [H,Finset.mul_sum]
 simp_rw [bil_smul]
 apply Finset.sum_congr rfl
 intro μ _;ring
#print axioms tensor_sym
#print axioms external_internal_cancel
#print axioms external_rotation_skew
#print axioms scalar_rotation_skew
#print axioms actual_mixed_velocity
end AdS5CFT4.SUSY.ClassicalSYM
