import AdS5CFT4.Perturbative.BESCuspCouplingPhysicalJet
import AdS5CFT4.Perturbative.GKPScalarFiniteGAbsolute

/-! The actual moving BES scalar density has a uniform local-in-g
linear spectral difference-quotient bound. This is the needed
physical unbounded-rapidity control for coupling differentiation
of the independent Basso excitation readouts. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

theorem quotientResponse_meas(g:ℝ):Measurable (quotientResponse g):=by
  unfold quotientResponse
  exact (frozenJet_meas g (physicalQuotient g)).sub (measurable_const.mul (Happly_cont _ _).measurable)

def scalarSlopeCap(g:ℝ):ℝ:=frozenCap g (physicalQuotient g)+
  4*(|g|+1)^2*localCap g*massHalf*(‖stateResponse g‖+1)

theorem scalarSlopeCap_nonneg(g:ℝ):0≤scalarSlopeCap g:=by
  unfold scalarSlopeCap
  positivity [frozenCap_nonneg g (physicalQuotient g),localCap_nonneg g,massHalf_nonneg]

theorem actual_quotient_slope_uniform(g:ℝ):
    ∀ᶠ h:ℝ in 𝓝[≠] 0,∀t:ℝ,|h⁻¹*(physicalQuotient (g+h) t-physicalQuotient g t)|≤
      scalarSlopeCap g*(1+|t|):=by
  have G:Tendsto (fun h:ℝ=>g+h) (𝓝[≠] 0) (𝓝 g):=by
    have T:Tendsto (fun h:ℝ=>h) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using T.const_add g
  have H:Tendsto (fun h=>stateSlope g h) (𝓝[≠] 0) (𝓝 (stateResponse g)):=
    (actual_BES_H_jet g).tendsto_slope_zero
  have P:∀ᶠ h in 𝓝[≠] 0,‖stateSlope g h‖≤‖stateResponse g‖+1:=
    (H.norm.eventually_lt_const (by linarith)).mono (fun _ T=>T.le)
  have Q:∀ᶠ h:ℝ in 𝓝[≠] 0,|h|≤1:=
    (((continuous_abs.tendsto 0).eventually_lt_const (by norm_num)).filter_mono nhdsWithin_le_nhds).mono (fun _ T=>T.le)
  filter_upwards [self_mem_nhdsWithin,Q,P,G (localCap_eventually g)] with h H0 H1 H2 K t
  change h≠0 at H0
  have T:|g+h|≤|g|+1:=(abs_add_le _ _).trans (by linarith)
  have S:(g+h)^2≤(|g|+1)^2:=by rw [←sq_abs (g+h)];exact pow_le_pow_left₀ (abs_nonneg _) T _
  rw [true_quotient_slope]
  have J:=frozenSlope_bound (g:=g) H0 H1 (physicalQuotient g) t
  have A:|Happly (fullKernel (g+h)) (stateSlope g h) t|≤localCap g*massHalf*(‖stateResponse g‖+1):=
    (Happly_bound _ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right K massHalf_nonneg) H2 (norm_nonneg _) (by positivity [localCap_nonneg g,massHalf_nonneg]))
  have R:|4*(g+h)^2*Happly (fullKernel (g+h)) (stateSlope g h) t|≤
      4*(|g|+1)^2*localCap g*massHalf*(‖stateResponse g‖+1):=by
    rw [abs_mul,abs_of_nonneg (show 0≤4*(g+h)^2 by positivity)]
    have U:=mul_le_mul (mul_le_mul_of_nonneg_left S (by norm_num:0≤(4:ℝ))) A (abs_nonneg _) (by positivity)
    exact U.trans_eq (by ring)
  apply (abs_sub _ _).trans (add_le_add J R |>.trans ?_)
  unfold scalarSlopeCap
  have Z:0≤4*(|g|+1)^2*localCap g*massHalf*(‖stateResponse g‖+1)*|t|:=by
    positivity [localCap_nonneg g,massHalf_nonneg]
  linarith only [Z]

theorem quotient_response_linear_bound(g t:ℝ):|quotientResponse g t|≤scalarSlopeCap g*(1+|t|):=by
  have H:=(actual_quotient_g_jet g t).tendsto_slope_zero
  have T:=continuous_abs.continuousAt.tendsto.comp H
  apply le_of_tendsto T
  filter_upwards [actual_quotient_slope_uniform g] with h U
  exact U t

theorem holeWeight_linear_L1:IntegrableOn (fun t:ℝ=>(1+|t|)*holeWeight t) (Ioi 0):=by
  apply ((integrableOn_exp_mul_Ioi (a:=(-1/8:ℝ)) (by norm_num) 0).const_mul 32).mono'
    (((continuous_const.add continuous_abs).measurable.mul
      (show Measurable holeWeight by unfold holeWeight;fun_prop)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  change 0<t at T
  change ‖(1+|t|)*holeWeight t‖≤32*exp ((-1/8)*t)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤1+|t| by positivity),
    abs_of_nonneg (holeWeight_nonneg T),abs_of_pos T]
  have P:1+t≤8*exp (t/8):=by linarith [Real.add_one_le_exp (t/8)]
  calc
    _≤(8*exp (t/8))*(4*exp (-t/4)):=mul_le_mul P (holeWeight_bound T) (holeWeight_nonneg T) (by positivity)
    _=32*exp ((-1/8)*t):=by rw [show 8*exp (t/8)*(4*exp (-t/4))=32*(exp (t/8)*exp (-t/4)) by ring,←exp_add];congr 2;ring

#print axioms actual_quotient_slope_uniform
#print axioms quotient_response_linear_bound
end AdS5CFT4.Perturbative.BES.Cusp
