import AdS5CFT4.Moduli.LLMAxisGammaVariance
/-! Actual microscopic axis kernel has unit integral over positive
squared radii; only the finite radial occupation weights differ. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real MeasureTheory Set Filter
open scoped Topology Interval

def microPrim(c s:ℝ):ℝ:= -c^2/(s+c^2)
theorem microPrim_jet {c:ℝ}(cp:0<c){s:ℝ}(hs:0≤s):
 HasDerivAt (microPrim c) (axisRadial c s) s:=by
 have J:=((hasDerivAt_const s (-c^2)).div ((hasDerivAt_id s).add_const (c^2)) (show id s+c^2≠0 by change s+c^2≠0;positivity))
 apply J.congr_deriv
 rw [axis_radial_eq c hs]
 unfold microscopicKernel
 simp only [id_eq]
 field_simp [show s+c^2≠0 by positivity]
 <;>ring

theorem microPrim_top(c:ℝ):Tendsto (microPrim c) atTop (𝓝 0):=by
 have J:=tendsto_atTop_add_const_right _ (c^2) tendsto_id
 have E: Tendsto (fun s:ℝ=> (s+c^2)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp J
 have H:=E.const_mul (-c^2)
 simp only [mul_zero] at H
 apply H.congr
 intro s
 unfold microPrim
 ring

theorem micro_mass {c:ℝ}(cp:0<c): IntegrableOn (axisRadial c) (Ioi 0) ∧
 (∫s in Ioi (0:ℝ),axisRadial c s)=1:=by
 have D := microPrim_jet cp (s:=0) le_rfl
 have E(s:ℝ)(hs:s∈Ioi (0:ℝ)):=microPrim_jet cp hs.le
 have I:=integrableOn_Ioi_deriv_of_nonneg D.continuousAt.continuousWithinAt E
  (fun s hs=>by unfold axisRadial microscopicKernel;positivity) (microPrim_top c)
 have J:=integral_Ioi_of_hasDerivAt_of_tendsto D.continuousAt.continuousWithinAt E I (microPrim_top c)
 refine ⟨I,J.trans ?_⟩
 unfold microPrim
 field_simp [cp.ne'] <;>ring

theorem micro_positive {c:ℝ}(cp:0<c)(s:ℝ):0<axisRadial c s:=by
 unfold axisRadial microscopicKernel
 apply div_pos (sq_pos_of_pos cp)
 exact sq_pos_of_pos (add_pos_of_nonneg_of_pos (le_max_right _ _) (sq_pos_of_pos cp))

theorem micro_exp_weight {c:ℝ}(cp:0<c):
  0<∫s in Ioi (0:ℝ),axisRadial c s*exp (-2*s):=by
 have M:IntegrableOn (fun s=>axisRadial c s*exp (-2*s)) (Ioi 0):=by
  simp_rw [mul_comm (axisRadial c _)]
  apply (micro_mass cp).1.bdd_mul (by fun_prop : AEStronglyMeasurable (fun s:ℝ=>exp (-2*s)) (volume.restrict (Ioi 0)))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le,exp_le_one_iff]
  have hs0:0<s:=hs
  linarith
 have P:0<∫s in (1:ℝ)..2,axisRadial c s*exp (-2*s):=by
  apply intervalIntegral.integral_pos (by norm_num)
   ((axis_cont cp).mul (by fun_prop)).continuousOn
  · intro s _;exact (mul_pos (micro_positive cp s) (exp_pos _)).le
  · exact ⟨1,by norm_num,mul_pos (micro_positive cp _) (exp_pos _)⟩
 rw [intervalIntegral.integral_of_le (by norm_num:(1:ℝ)≤2)] at P
 exact P.trans_le (setIntegral_mono_set M (.of_forall fun s=>(mul_pos (micro_positive cp s) (exp_pos _)).le)
  (.of_forall fun s hs=>show 0<s from lt_trans (by norm_num :0<(1:ℝ)) hs.1))

#print axioms micro_mass
#print axioms micro_exp_weight
end AdS5CFT4.Moduli.LLM.Probe
