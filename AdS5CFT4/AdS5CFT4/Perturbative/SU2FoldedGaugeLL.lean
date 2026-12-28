import AdS5CFT4.Perturbative.SU2FoldedFastLimit
import AdS5CFT4.Perturbative.SpinLongWave

/-! Independent weak-side one-loop coherent-row energy
for the same real, nonconstant folded spin texture.
Use the original finite-length bond expectation, including
the periodic seam, and the proved continuum theorem.
This is not a statement about an exact Bethe eigenstate
or fixed-charge projected wave at finite length. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Folded
open Real Complex Filter MeasureTheory LongWave
open scoped BigOperators Topology Interval ComplexConjugate
variable {q:ℝ}

def spinor(Q:0 < q)(H:q < 1)(x:ℝ):Spinor:=
  fun b=>if b then (physR Q H (2*π*x):ℂ) else (physC Q H (2*π*x):ℂ)
def spinDeriv(Q:0 < q)(H:q < 1)(x:ℝ):Spinor:=
  fun b=>if b then (2*π*dsR q (theta Q H (2*π*x)):ℝ)
    else (2*π*dsC q (theta Q H (2*π*x)):ℝ)

theorem spin_unit(Q:0 < q)(H:q < 1)(x:ℝ):mag (spinor Q H x)=1:=by
  simp [mag,spinor,Complex.normSq_apply,physC,physR]
  linear_combination c_sq Q H (theta Q H (2*π*x))

theorem spin_period(Q:0 < q)(H:q < 1):spinor Q H 1=spinor Q H 0:=by
  have P:theta Q H (2*π)=theta Q H 0+2*π:=by simpa using theta_period Q H 0
  funext b
  cases b <;>simp [spinor,physC,physR,P,c_shift2,r_shift]

theorem spin_jet(Q:0 < q)(H:q < 1)(x:ℝ)(b:Bool):
    HasDerivAt (fun t=>spinor Q H t b) (spinDeriv Q H x b) x:=by
  have A:HasDerivAt (fun t:ℝ=>2*π*t) (2*π) x:=
    by simpa using (hasDerivAt_id x).const_mul (2*π)
  cases b
  · have D:=(physical_c_deriv Q H (2*π*x)).comp x A
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x D using 1
    · rfl
    · simp [spinDeriv,mul_comm]
  · have D:=(physical_r_deriv Q H (2*π*x)).comp x A
    convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x D using 1
    · rfl
    · simp [spinDeriv,mul_comm]

theorem spinDeriv_cont(Q:0 < q)(H:q < 1)(b:Bool):
    Continuous (fun x=>spinDeriv Q H x b):=by
  have C:Continuous (theta Q H):=(chart Q H).symm.continuous
  have F:Continuous (r q):=by unfold r;fun_prop
  have G:=c_cont q
  cases b <;>simp only [spinDeriv,Bool.false_eq_true,if_false,if_true]
  · unfold dsC;fun_prop
  · unfold dsR;fun_prop

def blochV(Q:0 < q)(H:q < 1)(j:Fin 3)(x:ℝ):ℝ:=
  dbloch (spinor Q H x) (spinDeriv Q H x) j

theorem blochV_cont(Q:0 < q)(H:q < 1)(j:Fin 3):Continuous (blochV Q H j):=by
  have C (b:Bool):Continuous (fun x=>spinor Q H x b):=
    continuous_iff_continuousAt.mpr (fun x=>(spin_jet Q H x b).continuousAt)
  have V:=spinDeriv_cont Q H
  have A (b:Bool):Continuous (fun x=>conj (spinor Q H x b)):=Complex.conjCLE.continuous.comp (C b)
  have B (b:Bool):Continuous (fun x=>conj (spinDeriv Q H x b)):=Complex.conjCLE.continuous.comp (V b)
  have cross:Continuous (fun x=>conj (spinDeriv Q H x false)*spinor Q H x true+conj (spinor Q H x false)*spinDeriv Q H x true):=
    ((B false).mul (C true)).add ((A false).mul (V true))
  have diff:Continuous (fun x=>conj (spinor Q H x false)*spinDeriv Q H x false-conj (spinor Q H x true)*spinDeriv Q H x true):=
    ((A false).mul (V false)).sub ((A true).mul (V true))
  fin_cases j
  · exact continuous_const.mul (Complex.continuous_re.comp cross)
  · exact continuous_const.mul (Complex.continuous_im.comp cross)
  · exact continuous_const.mul (Complex.continuous_re.comp diff)

theorem genuine_bloch_speed(Q:0 < q)(H:q < 1)(x:ℝ):
    (∑ j:Fin 3,blochV Q H j x^2)=4*(2*π)^2*speed Q H (2*π*x):=by
  have I:(sip (spinor Q H x) (spinDeriv Q H x)).im=0:=by
    simp [sip,spinor,spinDeriv,Fintype.sum_bool,Complex.mul_im]
  have M:mag (spinDeriv Q H x)=(2*π)^2*speed Q H (2*π*x):=by
    simp [mag,spinDeriv,Complex.normSq_apply,speed]
    ring
  simp_rw [blochV]
  rw [hopf_tangent,spin_unit Q H,M,I]
  ring

theorem speed_cont(Q:0 < q)(H:q < 1):Continuous (speed Q H):=by
  change Continuous (fun s=>speed Q H s)
  simp_rw [speed_formula Q H]
  exact continuous_const.mul (continuous_const.sub ((physR_cont Q H).pow 2))

theorem measured_gauge_LL(Q:0 < q)(H:q < 1):
    (∑ j:Fin 3,∫ x in 0..1,blochV Q H j x^2)/(32*π^2)=LL Q H:=by
  rw [←intervalIntegral.integral_finsetSum]
  · simp_rw [genuine_bloch_speed Q H]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (speed Q H) (mul_ne_zero (by norm_num) Real.pi_ne_zero) ]
    simp only [mul_zero,mul_one,smul_eq_mul]
    unfold LL
    field_simp [Real.pi_ne_zero]
    <;>ring
  · intro j _
    exact ((blochV_cont Q H j).pow 2).intervalIntegrable _ _

theorem weak_gauge_limit(Q:0 < q)(H:q < 1):
    Tendsto (gauge (spinor Q H)) atTop (𝓝 (LL Q H)):=by
  rw [←measured_gauge_LL Q H]
  exact gauge_continuum _ (spin_unit Q H) (spin_period Q H) _
    (fun j x=>dbloch_deriv (spin_jet Q H x) j) (blochV_cont Q H)

theorem two_independent_folded_limits(Q:0 < q)(H:q < 1):
    Tendsto (gauge (spinor Q H)) atTop
      (𝓝 (2*K q*(E q-(1-q^2)*K q)/π^2)) ∧
    Tendsto (fun ω:ℝ=>J Q H ω*(kappa q ω-J Q H ω)) atTop
      (𝓝 (2*K q*(E q-(1-q^2)*K q)/π^2)):=by
  rw [←elliptic_LL Q H]
  exact ⟨weak_gauge_limit Q H,physical_fast_limit Q H⟩

#print axioms genuine_bloch_speed
#print axioms two_independent_folded_limits
end AdS5CFT4.Perturbative.SU2Folded
