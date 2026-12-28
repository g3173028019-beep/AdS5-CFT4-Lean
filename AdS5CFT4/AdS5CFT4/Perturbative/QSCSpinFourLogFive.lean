import AdS5CFT4.Perturbative.QSCSpinFourTwoLoopReadout
/-! # Actual fourth and fifth logarithmic derivatives of Q₀
The perturbative spectral operator at three loops uses the fifth
logarithmic derivative at ±i/2. Differentiate the previously checked
rational logarithmic derivative on the genuine nonzero patch, without
choosing a global branch of complex log. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Complex

def Q4fourth(_u:ℂ):ℂ:=24

theorem third_derivative(u:ℂ):HasDerivAt Q4third (Q4fourth u) u:=by
  unfold Q4third Q4fourth
  simpa using (hasDerivAt_id' u).const_mul (24:ℂ)
theorem fourth_derivative(u:ℂ):HasDerivAt Q4fourth 0 u:=hasDerivAt_const u 24

def logD4(u:ℂ):ℂ:=Q4fourth u/Q4 u-4*Q4third u*Q4prime u/Q4 u^2-
  3*(Q4second u)^2/Q4 u^2+12*Q4second u*(Q4prime u)^2/Q4 u^3-
  6*(Q4prime u)^4/Q4 u^4
def logD5(u:ℂ):ℂ:= -5*Q4fourth u*Q4prime u/Q4 u^2-
    10*Q4third u*Q4second u/Q4 u^2+
    20*Q4third u*(Q4prime u)^2/Q4 u^3+
    30*(Q4second u)^2*Q4prime u/Q4 u^3-
    60*Q4second u*(Q4prime u)^3/Q4 u^4+
    24*(Q4prime u)^5/Q4 u^5

theorem logD3_jet {u:ℂ}(N:Q4 u≠0):HasDerivAt logD3 (logD4 u) u:=by
  let H:=Q4_HasDerivAt u
  let A:HasDerivAt Q4prime (Q4second u) u:=prime_derivative u
  let B:HasDerivAt Q4second (Q4third u) u:=second_derivative u
  let C:HasDerivAt Q4third (Q4fourth u) u:=third_derivative u
  have E1:=C.div H N
  have E2:=((B.mul A).const_mul (3:ℂ)).div (H.pow 2) (pow_ne_zero 2 N)
  have E3:=((A.pow 3).const_mul (2:ℂ)).div (H.pow 3) (pow_ne_zero 3 N)
  unfold logD3 logD4
  convert (E1.sub E2).add E3 using 1
  · funext x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.mul_apply,Pi.pow_apply]
    ring
  · simp only [Pi.mul_apply,Pi.pow_apply]
    norm_num
    field_simp [N] <;>ring

theorem logD4_jet {u:ℂ}(N:Q4 u≠0):HasDerivAt logD4 (logD5 u) u:=by
  let H:=Q4_HasDerivAt u
  let A:HasDerivAt Q4prime (Q4second u) u:=prime_derivative u
  let B:HasDerivAt Q4second (Q4third u) u:=second_derivative u
  let C:HasDerivAt Q4third (Q4fourth u) u:=third_derivative u
  let D:HasDerivAt Q4fourth 0 u:=fourth_derivative u
  have E1:=D.div H N
  have E2:=((C.mul A).const_mul (4:ℂ)).div (H.pow 2) (pow_ne_zero 2 N)
  have E3:=((B.pow 2).const_mul (3:ℂ)).div (H.pow 2) (pow_ne_zero 2 N)
  have E4:=((B.mul (A.pow 2)).const_mul (12:ℂ)).div (H.pow 3) (pow_ne_zero 3 N)
  have E5:=((A.pow 4).const_mul (6:ℂ)).div (H.pow 4) (pow_ne_zero 4 N)
  unfold logD4 logD5
  convert (((E1.sub E2).sub E3).add E4).sub E5 using 1
  · funext x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.mul_apply,Pi.pow_apply]
    ring
  · simp only [Pi.mul_apply,Pi.pow_apply]
    norm_num
    field_simp [N] <;>ring

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.logD3_jet
#print axioms AdS5CFT4.Perturbative.QSC.logD4_jet
