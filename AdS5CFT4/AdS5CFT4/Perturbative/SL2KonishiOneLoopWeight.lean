import AdS5CFT4.Perturbative.SL2KonishiOneLoopSource

/-! Real normalized one-loop Konishi structure-constant jet. The
source Eq.(33) on the two-particle state with ell_31=1 reduces
through first order to A=2h−2 exp(−ip), since the measured counting
phase is stationary to first order. The measure is
(1−A_spectral)^2/(1−2A_spectral cos p+A_spectral²);
A_spectral=3x+o(x), cos p0=−1/2. Thus the frozen-numerator/denominator
model muPath has the same first jet. We differentiate the explicit
real source factors; the bootstrap and first-order ABA source are
physical inputs, not a whole finite-volume theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2TreeHexagon
open Real

def partR(x:ℝ):ℝ:=2*hR x-2*Real.cos (pPath x)
def partI(x:ℝ):ℝ:=2*hI x+2*Real.sin (pPath x)
def partSq(x:ℝ):ℝ:=partR x^2+partI x^2
def normNumerator(x:ℝ):ℝ:=muPath x^2*partSq x
def weightJet(x:ℝ):ℝ:=normNumerator x/gaudinJet x

theorem hR_zero:hR 0=1/4:=by unfold hR;rw [baseR_zero,baseI_zero,zR_zero,zI_zero];ring
theorem hI_zero:hI 0=Real.sqrt 3/4:=by unfold hI;rw [baseR_zero,baseI_zero,zR_zero,zI_zero];ring
theorem partR_zero:partR 0=3/2:=by unfold partR;rw [hR_zero,p0cos];ring
theorem partI_zero:partI 0=3*Real.sqrt 3/2:=by unfold partI;rw [hI_zero,p0sin];ring
theorem partSq_zero:partSq 0=9:=by unfold partSq;rw [partR_zero,partI_zero];nlinarith [Real.sq_sqrt (by norm_num:0 ≤ (3:ℝ))]
theorem numerator_zero:normNumerator 0=9:=by simp [normNumerator,mu_zero,partSq_zero]

theorem partR_deriv:HasDerivAt partR (-6) 0:=by
  convert (hR_deriv.const_mul 2).sub (cPath_deriv.const_mul 2) using 1
  · rfl
  · norm_num

theorem partI_deriv:HasDerivAt partI 0 0:=by
  convert (hI_deriv.const_mul 2).add (sPath_deriv.const_mul 2) using 1
  · rfl
  · ring

theorem partSq_deriv:HasDerivAt partSq (-18) 0:=by
  convert (partR_deriv.pow 2).add (partI_deriv.pow 2) using 1
  · rfl
  · rw [partR_zero,partI_zero];norm_num

theorem numerator_deriv:HasDerivAt normNumerator (-180) 0:=by
  convert (mu_deriv.pow 2).mul partSq_deriv using 1
  · rfl
  · norm_num [mu_zero,partSq_zero,Pi.pow_apply]

theorem actual_weight_jet:weightJet 0=1/6∧HasDerivAt weightJet (-2) 0:=by
  constructor
  · unfold weightJet;rw [numerator_zero,gaudinJet_zero];norm_num
  · convert numerator_deriv.div gaudin_jet_hasDerivAt (by rw [gaudinJet_zero];norm_num) using 1
    · rfl
    · rw [numerator_zero,gaudinJet_zero]
      norm_num

/-- Independent field-theory finite charged collinear OPE comparison:
historical measured b_2=-3 is the coefficient of C'/C per a=gYM²N/(4π²)=4g²
with the convention C'/C = N gYM² b_2/(8π²)=2g² b_2.
Squaring the structure coefficient gives relative -12g², absolute -2
in the independently normalized tree ratio 1/6. -/
theorem independent_one_loop_comparison:
    2*(2*(-3:ℝ))*gaugeTreeRatio 2= -2:=by norm_num [gaugeTreeRatio,Nat.choose]

#print axioms actual_weight_jet
#print axioms independent_one_loop_comparison
end AdS5CFT4.Perturbative.SL2TreeHexagon
