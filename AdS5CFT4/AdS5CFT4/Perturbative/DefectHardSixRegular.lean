import AdS5CFT4.Perturbative.DefectHardSixModes

/-! The regular m²=6 radial mode has a true nonsingular positive
integral representation, obtained from an explicit exponential times
polynomial primitive. This proves the near-boundary x³ behavior and
allows global absolute Fourier control without cancellation of
separately divergent inverse powers. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectCorrelator.HardSix
open Real Set Filter MeasureTheory
open scoped Topology Interval

def weight(t:ℝ):ℝ:=(1-t^2)^2
def polyPrim(x t:ℝ):ℝ:=
  (1-2*t^2+t^4)/x+(4*t-4*t^3)/x^2+(-4+12*t^2)/x^3-24*t/x^4+24/x^5
def polyD(x t:ℝ):ℝ:=
  (-4*t+4*t^3)/x+(4-12*t^2)/x^2+24*t/x^3-24/x^4
def primitive(x t:ℝ):ℝ:=exp (x*t)*polyPrim x t

theorem poly_jet(x t:ℝ):HasDerivAt (polyPrim x) (polyD x t) t:=by
  have I:=hasDerivAt_id t
  have A:HasDerivAt (fun y:ℝ=>y^2) (2*t) t:=by
    convert I.pow 2 using 1
    · rfl
    · norm_num
  have B:HasDerivAt (fun y:ℝ=>y^3) (3*t^2) t:=by
    convert I.pow 3 using 1
    · rfl
    · norm_num
  have C:HasDerivAt (fun y:ℝ=>y^4) (4*t^3) t:=by
    convert I.pow 4 using 1
    · rfl
    · norm_num
  have D0:=(((A.const_mul 2).const_sub 1).add C).div_const x
  have D1:=((I.const_mul 4).sub (B.const_mul 4)).div_const (x^2)
  have D2:=((A.const_mul 12).add_const (-4)).div_const (x^3)
  have D3:=(I.const_mul 24).div_const (x^4)
  have J:=(((D0.add D1).add D2).sub D3).add_const (24/x^5)
  convert J using 1
  · funext y;simp only [polyPrim,Pi.add_apply,Pi.sub_apply,id_eq];ring
  · unfold polyD
    ring

theorem primitive_jet(x t:ℝ)(X:x≠0):
    HasDerivAt (primitive x) (exp (x*t)*weight t) t:=by
  have E:HasDerivAt (fun y:ℝ=>exp (x*y)) (exp (x*t)*x) t:=by
    simpa [Function.comp_def] using ((hasDerivAt_exp (x*t)).comp t ((hasDerivAt_id t).const_mul x))
  convert E.mul (poly_jet x t) using 1
  · rfl
  · unfold weight polyPrim polyD
    field_simp [X] <;>ring

def regularIntegral(x:ℝ):ℝ:=∫t in (-1:ℝ)..1,exp (x*t)*weight t

theorem actual_regular_integral(x:ℝ)(X:0<x):
    regular x=x^3/8*regularIntegral x:=by
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (fun t _=>primitive_jet x t X.ne')
    ((show Continuous (fun t:ℝ=>exp (x*t)*weight t) by unfold weight;fun_prop).intervalIntegrable _ _)
  unfold regularIntegral regular mode
  rw [J]
  unfold primitive polyPrim
  norm_num
  field_simp [X.ne'] <;>ring

theorem regularIntegral_zero:regularIntegral 0=16/15:=by
  have D(t:ℝ):HasDerivAt (fun t:ℝ=>t-2*t^3/3+t^5/5) (weight t) t:=by
    have I:=hasDerivAt_id t
    have U:=I.sub (((I.pow 3).const_mul 2).div_const 3)
    have V:=U.add ((I.pow 5).div_const 5)
    convert V using 1
    · rfl
    · unfold weight
      simp
      ring
  unfold regularIntegral
  simp only [zero_mul,exp_zero,one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t)
    ((show Continuous weight by unfold weight;fun_prop).intervalIntegrable _ _)]
  norm_num

theorem regularIntegral_cont:Continuous regularIntegral:=by
  unfold regularIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
  unfold Function.uncurry weight
  fun_prop

theorem integral_weight:∫t in (-1:ℝ)..1,weight t=16/15:=by
  simpa [regularIntegral] using regularIntegral_zero

theorem regularIntegral_bounds(x:ℝ)(X:0≤x):
    exp (-x)*(16/15)≤regularIntegral x ∧ regularIntegral x≤exp x*(16/15):=by
  have W:Continuous weight:=by unfold weight;fun_prop
  have F:Continuous (fun t:ℝ=>exp (x*t)*weight t):=by unfold weight;fun_prop
  have A:=((W.const_mul (exp (-x))).intervalIntegrable (μ:=volume) (-1) 1)
  have B:=F.intervalIntegrable (μ:=volume) (-1) 1
  have C:=((W.const_mul (exp x)).intervalIntegrable (μ:=volume) (-1) 1)
  have L:=intervalIntegral.integral_mono_on (by norm_num:(-1:ℝ)≤1) A B
    (fun t T=>mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left T.1 X]:-x≤x*t)) (by unfold weight;positivity))
  have U:=intervalIntegral.integral_mono_on (by norm_num:(-1:ℝ)≤1) B C
    (fun t T=>mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left T.2 X]:x*t≤x)) (by unfold weight;positivity))
  change (∫t in (-1:ℝ)..1,exp (-x)*weight t)≤regularIntegral x at L
  change regularIntegral x≤∫t in (-1:ℝ)..1,exp x*weight t at U
  rw [intervalIntegral.integral_const_mul,integral_weight] at L U
  exact ⟨L,U⟩

theorem regular_positive(x:ℝ)(X:0<x):0<regular x:=by
  rw [actual_regular_integral x X]
  exact mul_pos (by positivity) ((by positivity:0<exp (-x)*(16/15)).trans_le (regularIntegral_bounds x X.le).1)

theorem regular_boundary:Tendsto (fun x=>regular x/x^3) (𝓝[>] 0) (𝓝 (2/15)):=by
  have H: Tendsto (fun x=>regularIntegral x/8) (𝓝[>] 0) (𝓝 (2/15)):=by
    have T:=(regularIntegral_cont.continuousAt (x:=(0:ℝ))).tendsto.div_const 8
    rw [regularIntegral_zero] at T
    norm_num at T
    exact T.mono_left nhdsWithin_le_nhds
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  have X0:0<x:=X
  rw [actual_regular_integral x X0]
  field_simp [X0.ne']

#print axioms actual_regular_integral
#print axioms regularIntegral_zero
#print axioms regular_boundary
#print axioms regularIntegral_bounds
end AdS5CFT4.Perturbative.DefectCorrelator.HardSix
