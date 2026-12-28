import AdS5CFT4.Localization.UnequalDefectBesselCorrection
/-! The physical one-point normalization (2108.13432 Eq.2.25)
uses x=√λ/2, with N a_J=√J·x/(√2)^J · I_J(2x)/I_1(2x).
The center-decoupling and identification of this planar localized
observable with protected CPO one-point functions are physical inputs.
The exact additive first correction follows from true measured Bessel
ratios, not inserted from the strong bulk correlator. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect

def onepoint (j:ℕ)(x:ℝ):ℝ:=√j*x/(√2)^j*modeRatio j x

lemma two_point_product (x:ℝ):
    onepoint 2 x*onepoint 3 x=√3/4*x^2*modeRatio 2 x*modeRatio 3 x:=by
  unfold onepoint
  norm_num
  have H:√(2:ℝ)*√2=2:=by nlinarith [Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)]
  have J:√(2:ℝ)^3=2*√2:=by rw [pow_succ,show √(2:ℝ)^2=2 by exact Real.sq_sqrt (by norm_num)]
  rw [J]
  field_simp [show √(2:ℝ)≠0 by positivity]
  nlinarith only [H,congrArg (fun t:ℝ=> t*√3*x^2*modeRatio 2 x*modeRatio 3 x) H]

theorem ratio_product_correction:
    Tendsto (fun x:ℝ => x*(modeRatio 2 x*modeRatio 3 x-1)) atTop (𝓝 (-11/4)) :=by
  have A:=all_mode_correction 1
  have B:=all_mode_correction 2
  norm_num at A B
  have R:=read_ratio 3 B
  have T:=(A.mul R).add B
  have E: (-(3/4:ℝ))*1+(-(2:ℝ))=(-11/4:ℝ):=by norm_num
  rw [E] at T
  apply T.congr'
  exact Eventually.of_forall fun x=>by 
    change x*(modeRatio 2 x-1)*modeRatio 3 x+x*(modeRatio 3 x-1)=_
    ring

/-- In the common units √(3λ)/N², the actual first correction to the
factorized defect identity is −11/32, matching (5.26) of 2205.09765. -/
theorem identity_correction:
    Tendsto (fun x:ℝ =>(onepoint 2 x*onepoint 3 x-√3/4*x^2)/(2*√3*x)) atTop (𝓝 (-11/32)) :=by
  have T:=ratio_product_correction.div_const 8
  have E:(-11/4:ℝ)/8=(-11/32:ℝ):=by norm_num
  rw [E] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  rw [two_point_product]
  field_simp [X.ne',show √(3:ℝ)≠0 by positivity]
  ring

/-- With the protected single-trace planar OPE normalization
N λ233=3√2 (independently from the defect), the normalized selected
bulk cut tends to 3/4. -/
theorem cubic_cut_coefficient:
    Tendsto (fun x:ℝ =>3*√2*onepoint 3 x/(2*√3*x)) atTop (𝓝 (3/4)):=by
  have T:=(read_ratio 3 (all_mode_correction 2)).const_mul (3/4)
  simp only [mul_one] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  unfold onepoint
  norm_num
  have E:√(2:ℝ)^3=2*√2:=by rw [pow_succ,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]
  rw [E]
  field_simp [X.ne',show √(2:ℝ)≠0 by positivity,show √(3:ℝ)≠0 by positivity]
  ring

#print axioms identity_correction
#print axioms cubic_cut_coefficient
end AdS5CFT4.Localization.UnequalDefect
