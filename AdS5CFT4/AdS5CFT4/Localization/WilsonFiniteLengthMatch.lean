import AdS5CFT4.Localization.WilsonFiniteLengthAngleValue
/-! Equal-s BPS subtraction in the literal rotating worldsheet
family (151): actual existence of a matched A=1 turning point,
and control of its limit. No assumption of an inverse expansion. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength
local notation "posZero" => 𝓝[>] (0:ℝ)

lemma K_contAt{d:ℝ}(D:0<d)(D1:d<1):ContinuousAt K d:=by
  unfold ContinuousAt K
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤π/2)]
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _:ℝ=>(Real.sqrt (d/2))⁻¹)
  · exact Eventually.of_forall (fun z=>((Real.continuous_sqrt.comp (q_cont_t z)).measurable.inv).aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (show d/2<d by linarith) (show d<(1+d)/2 by linarith)] with z Z
    exact Eventually.of_forall (fun t=>by
      have P:0<z:=(by positivity:0<d/2).trans_le Z.1
      have R:z≤1:=Z.2.trans (by linarith)
      have H:Real.sqrt (d/2)≤Real.sqrt (q z t):=Real.sqrt_le_sqrt (Z.1.trans (q_lower P R t))
      have U:0<Real.sqrt (d/2):=Real.sqrt_pos.2 (by positivity)
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      exact (inv_le_inv₀ (Real.sqrt_pos.2 (q_pos P t)) U).2 H)
  · exact integrableOn_const (by simp [Real.volume_Ioc])
  · exact Eventually.of_forall (fun t=>(((Real.continuous_sqrt.comp (q_cont_d t)).continuousAt.inv₀
      (Real.sqrt_pos.2 (q_pos D t)).ne').tendsto))

lemma bps_actual{e:ℝ}(H:e∈Ioo 0 1):sHalf e 1=Real.sqrt (1-e)*K e:=by
  have V:Valid e 1:=⟨le_rfl,H.1,by simpa using H.2⟩
  rw [(s_actual V).2,div_eq_mul_inv,←hPref_eq V]
  norm_num [hPref,P,compD,mul_comm]

lemma bps_cont:ContinuousOn (fun e=>sHalf e 1) (Ioo 0 1):=by
  apply ContinuousOn.congr (f:=fun e:ℝ=>Real.sqrt (1-e)*K e) _
  · intro e E
    exact bps_actual E
  · intro e E
    have H:ContinuousAt (fun x:ℝ=>Real.sqrt (1-x)) e:=(Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
    exact (H.mul (K_contAt E.1 E.2)).continuousWithinAt

lemma s_top{a:ℝ}(A:1≤a):Tendsto (fun e=>sHalf e a) posZero atTop:=by
  let c:=Real.log 4-Real.log (2*a-1)/2
  apply tendsto_atTop.2
  intro b
  have H:= (s_log_limit A).eventually (Ioi_mem_nhds (show c-1<c by dsimp [c];linarith))
  have J:=Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (2*(c-1-b)))
  filter_upwards [H,J] with e E L
  change c-1<sHalf e a+Real.log e/2 at E
  linarith

lemma K_upper{d:ℝ}(D:0<d)(D1:d≤1):
    K d≤π/(2*Real.sqrt d):=by
  have H:Continuous (fun t=>(Real.sqrt (q d t))⁻¹):=(Real.continuous_sqrt.comp (q_cont_t d)).inv₀ (fun t=>(Real.sqrt_pos.2 (q_pos D t)).ne')
  have J:IntervalIntegrable (fun _:ℝ=>(Real.sqrt d)⁻¹) volume 0 (π/2):=continuous_const.intervalIntegrable _ _
  have C:(0:ℝ)≤π/2:=by positivity
  unfold K
  calc
    _≤∫t in (0:ℝ)..π/2,(Real.sqrt d)⁻¹:=intervalIntegral.integral_mono_on C (H.intervalIntegrable _ _) J
      (fun t _=>(inv_le_inv₀ (Real.sqrt_pos.2 (q_pos D t)) (Real.sqrt_pos.2 D)).2 (Real.sqrt_le_sqrt (q_lower D D1 t)))
    _=_:=by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul];ring

lemma K_nonneg{d:ℝ}(D:0<d):0≤K d:=by
  unfold K
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤π/2)]
  exact integral_nonneg (fun t=>inv_nonneg.2 (Real.sqrt_nonneg _))

lemma bps_upper{e:ℝ}(E:e∈Ioo 0 1):sHalf e 1≤π/(2*Real.sqrt e):=by
  rw [bps_actual E]
  have H:Real.sqrt (1-e)≤1:=by
    calc _≤Real.sqrt 1:=Real.sqrt_le_sqrt (by linarith [E.1])
         _=_:=Real.sqrt_one
  calc _≤1*K e:=mul_le_mul_of_nonneg_right H (K_nonneg E.1)
       _≤_:=by rw [one_mul];exact K_upper E.1 E.2.le

lemma exists_bps_match{y:ℝ}(Y:sHalf (1/2) 1≤y):∃e∈Ioc (0:ℝ) (1/2),sHalf e 1=y:=by
  have H:∀ᶠ e in posZero,0<e ∧ e<1/2 ∧ y ≤ sHalf e 1:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      (tendsto_atTop.1 (s_top (a:=1) le_rfl)) y] with e E B L
    exact ⟨E,B,L⟩
  obtain ⟨e,E,B,L⟩:=H.exists
  have C:ContinuousOn (fun e=>sHalf e 1) (Icc e (1/2)):=bps_cont.mono (fun t T=>⟨E.trans_le T.1,T.2.trans_lt (by norm_num)⟩)
  obtain ⟨z,Z,HZ⟩:=intermediate_value_Icc' B.le C (show y∈Icc (sHalf (1/2) 1) (sHalf e 1) from ⟨Y,L⟩)
  exact ⟨z,⟨E.trans_le Z.1,Z.2⟩,HZ⟩

def matchE(a e:ℝ):ℝ:=by
  classical
  exact if h:∃z∈Ioc (0:ℝ) (1/2),sHalf z 1=sHalf e a then Classical.choose h else 1/2

lemma match_spec{a:ℝ}(A:1≤a):∀ᶠ e in posZero,matchE a e∈Ioc (0:ℝ) (1/2) ∧ sHalf (matchE a e) 1=sHalf e a:=by
  filter_upwards [(tendsto_atTop.1 (s_top A)) (sHalf (1/2) 1)] with e E
  have H:=exists_bps_match E
  classical
  unfold matchE
  rw [dif_pos H]
  exact Classical.choose_spec H

lemma match_limit{a:ℝ}(A:1≤a):Tendsto (matchE a) posZero posZero:=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,(match_spec A).mono (fun e E=>E.1.1)⟩
  rw [Metric.tendsto_nhds]
  intro η H
  filter_upwards [match_spec A,(tendsto_atTop.1 (s_top A)) (π/(2*Real.sqrt η)+1)] with e E T
  rw [Real.dist_eq,sub_zero,abs_of_pos E.1.1]
  by_contra! N
  have V:matchE a e∈Ioo (0:ℝ) 1:=⟨E.1.1,E.1.2.trans_lt (by norm_num)⟩
  have J:=bps_upper V
  have U:π/(2*Real.sqrt (matchE a e))≤π/(2*Real.sqrt η):=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by gcongr)
  rw [E.2] at J
  linarith

#print axioms exists_bps_match
#print axioms match_limit
end AdS5CFT4.Localization.WilsonFiniteLength
