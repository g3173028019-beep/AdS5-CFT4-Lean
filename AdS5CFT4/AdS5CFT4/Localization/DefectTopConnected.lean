import AdS5CFT4.Localization.DefectTopCorrection
/-! # First genuine connected four-point coefficient on the planar circle
The original normalized sinh-measure moments receive controlled 1/L
corrections at each fixed polynomial order. In particular μ₂=1−3/(2L)
+o(1/L), μ₄=3−12/L+o(1/L), so the disconnected subtractions leave
L(μ₄−3μ₂²)→−3. In physical twisted normalization the connected
four-point divided by L tends to −3/(16π⁴), the independently
calculated classical string contact coefficient quoted in 1802.05201
eq. (6.45). Here only the gauge-side correction is proved; no claim
is made that the full quartic string diagram has been formalized. -/
open Real Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectTopConnected
open DefectTopSaddle DefectTopMoment DefectTopOPE DefectTopCorrection
theorem gaussian_abs_L1(n:ℕ):Integrable (fun x:ℝ ↦|x|^n*gauss x):=by
  convert (gaussian_bound_L1 n).const_mul 2 using 1
  funext x;unfold gauss;ring
theorem correction_bound_L1(n:ℕ):
    Integrable (fun x:ℝ ↦|x|^n*((x^4/4+x^2/2+1)*gauss x)):=by
  have A:=((gaussian_abs_L1 (n+4)).const_mul (1/4:ℝ)).add
      (((gaussian_abs_L1 (n+2)).const_mul (1/2:ℝ)).add (gaussian_abs_L1 n))
  convert A using 1
  funext x
  have H2:|x|^2=x^2:=sq_abs x
  have H4:|x|^4=x^4:=by rw [←abs_pow,abs_of_nonneg (by positivity)]
  change |x|^n*((x^4/4+x^2/2+1)*gauss x)=(1/4)* (|x|^(n+4)*gauss x)+((1/2)*(|x|^(n+2)*gauss x)+|x|^n*gauss x)
  rw [pow_add _ n 4,pow_add _ n 2,H4,H2];ring
theorem scaledL1 {L:ℝ}(H:0< L)(n:ℕ):Integrable (fun x:ℝ ↦x^n*K L x):=by
  apply (gaussian_bound_L1 n).mono' (by unfold K rad;fun_prop)
  exact ae_of_all _ fun x ↦by
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (K_nonneg H.le x),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (K_bound H x) (by positivity)
theorem correction_integral {L:ℝ}(H:0< L)(n:ℕ):
    (∫x:ℝ,x^n*corr L x)=L*(scaled L n-G n/2):=by
  have E(x:ℝ):x^n*corr L x=L*(x^n*K L x-(x^n*gauss x)/2):=by unfold corr;ring
  simp_rw [E];unfold gauss;rw [integral_const_mul,integral_sub (scaledL1 H n) ((gaussL1 n).div_const 2),integral_div] <;> rfl
theorem integral_limit(n:ℕ):
    Tendsto (fun L:ℝ ↦L*(scaled L n-G n/2)) atTop (𝓝 (-G (n+4)/16)):=by
  have A:=tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (l:=(atTop:Filter ℝ)) (F:=fun L x ↦x^n*corr L x)
    (f:=fun x ↦ -(x^(n+4)*gauss x)/16)
    (fun x ↦|x|^n*((x^4/4+x^2/2+1)*gauss x))
    (Eventually.of_forall (fun L ↦by unfold corr K rad gauss;fun_prop))
    ?_ (correction_bound_L1 n) ?_
  · rw [integral_div,integral_neg] at A
    change Tendsto (fun L:ℝ ↦∫x:ℝ,x^n*corr L x) atTop (𝓝 (-G (n+4)/16)) at A
    apply A.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
    exact correction_integral H n
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
    exact ae_of_all _ fun x ↦by
      rw [Real.norm_eq_abs,abs_mul,abs_pow];exact mul_le_mul_of_nonneg_left (corr_bound H x) (by positivity)
  · exact ae_of_all _ fun x ↦by
      convert (corr_limit x).const_mul (x^n) using 1
      rw [pow_add];ring
theorem scaled_pos {L:ℝ}(H:0< L):0<scaled L 0:=by
  rw [rescale H 0,pow_one];exact mul_pos (mul_pos (sqrt_pos.mpr H) (exp_pos _)) (Jpos H)
theorem ratio_correction (n:ℕ):
    Tendsto (fun L:ℝ ↦L*((sqrt L)^n*J L n/J L 0-tiltedMoment n 0)) atTop
       (𝓝 (-(tiltedMoment (n+4) 0-tiltedMoment n 0*tiltedMoment 4 0)/8)):=by
  let m:=tiltedMoment n 0
  have Z:G 0≠0:=by rw [G0];positivity
  have Z2:G 0/2≠0:=div_ne_zero Z (by norm_num)
  have T0:=((integral_limit n).sub ((integral_limit 0).const_mul m)).div (moment_limit 0) Z2
  have T:Tendsto (fun L:ℝ ↦(L*(scaled L n-G n/2)-m*(L*(scaled L 0-G 0/2)))/scaled L 0)
      atTop (𝓝 (-(tiltedMoment (n+4) 0-tiltedMoment n 0*tiltedMoment 4 0)/8)):=by
    convert T0 using 1
    apply congrArg nhds
    unfold m;rw [←normal_moment (n+4),←normal_moment n,←normal_moment 4]
    field_simp [Z] <;> ring
  apply T.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
  rw [←rescaled_ratio H n,show m=tiltedMoment n 0 by rfl,←normal_moment n]
  field_simp [Z,(scaled_pos H).ne'] <;> ring
theorem moment6_value:tiltedMoment 6 0=15:=by
  have E:=tiltedMoment_recurrence 4 0
  norm_num [moment4_value] at E ⊢;exact E
theorem moment8_value:tiltedMoment 8 0=105:=by
  have E:=tiltedMoment_recurrence 6 0
  norm_num [moment6_value] at E ⊢;exact E
theorem second_correction:Tendsto (fun L:ℝ ↦L*(m₂ L-1)) atTop (𝓝 (-3/2)):=by
  have H:=ratio_correction 2
  norm_num [moment2_value,moment4_value,moment6_value] at H
  rw [show (-3/2:ℝ)=-(3/2) by ring];simpa [m₂,polyEval_Xpow] using H
theorem fourth_correction:Tendsto (fun L:ℝ ↦L*(m₄ L-3)) atTop (𝓝 (-12)):=by
  have H:=ratio_correction 4
  norm_num [moment4_value,moment8_value] at H
  simpa [m₄,polyEval_Xpow] using H
def kurtosis(L:ℝ):ℝ:=m₄ L-3*(m₂ L)^2
theorem kurtosis_limit:Tendsto (fun L:ℝ ↦L*kurtosis L) atTop (𝓝 (-3)):=by
  have H:=fourth_correction.sub (((m₂_limit.add_const 1).mul second_correction).const_mul 3)
  convert H using 1
  · funext L;unfold kurtosis;ring
  · norm_num
def connected4(L:ℝ):ℝ:=(L/(2*π))^4*(J L 4/J L 0-3*(J L 2/J L 0)^2)
theorem scaled_connected4 {L:ℝ}(H:0< L):connected4 L/L=L*kurtosis L/(16*π^4):=by
  unfold connected4 kurtosis m₂ m₄;rw [polyEval_Xpow,polyEval_Xpow]
  rw [show sqrt L^4=L^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt H.le],sq_sqrt H.le]
  field_simp [H.ne',pi_ne_zero,(Jpos H).ne'] <;> ring
theorem connected_limit:Tendsto (fun L:ℝ ↦connected4 L/L) atTop (𝓝 (-3/(16*π^4))) :=by
  apply (kurtosis_limit.div_const (16*π^4)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L H
  exact (scaled_connected4 H).symm
#print axioms integral_limit
#print axioms ratio_correction
#print axioms connected_limit
end AdS5CFT4.Localization.DefectTopConnected
