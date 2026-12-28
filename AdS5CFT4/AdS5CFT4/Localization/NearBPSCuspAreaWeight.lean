import AdS5CFT4.Localization.NearBPSCuspSphere
/-! The true sphere area density sech² τ has integral 2 on the whole
cylinder. A sequence of actual compactly supported smooth longitude
profiles is one on an expanding interval and zero at the endpoints;
its weighted area converges by genuine dominated convergence.
-/
noncomputable section
open Real MeasureTheory Set Filter Metric
open scoped Topology
namespace AdS5CFT4.Localization.NearBPSCusp
lemma k_as_exp(t:ℝ):k t=(1-exp (-2*t))/(1+exp (-2*t)):=by
  unfold k
  rw [Real.tanh_eq,show -2*t=(-t)-t by ring,Real.exp_sub]
  field_simp [Real.exp_ne_zero]
lemma k_top:Tendsto k atTop (𝓝 1):=by
  have A:Tendsto (fun t:ℝ↦exp (-2*t)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (show (-2:ℝ)<0 by norm_num)).2 tendsto_id)
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).sub A).div
    ((tendsto_const_nhds (x:=(1:ℝ))).add A) (by norm_num)
  simp only [sub_zero,add_zero,one_div,inv_one] at H
  exact H.congr (fun t↦(k_as_exp t).symm)
lemma k_bot:Tendsto k atBot (𝓝 (-1)):=by
  have H:=(k_top.comp tendsto_neg_atBot_atTop).neg
  apply H.congr
  intro t
  simp [k,Real.tanh_neg]
def areaWeight(t:ℝ):ℝ:=h t^2
lemma weight_int:Integrable areaWeight:=by
  have H:IntegrableOn areaWeight (Ioi (0:ℝ)):=integrableOn_Ioi_deriv_of_nonneg'
    (fun t _↦k_jet t) (fun t _↦sq_nonneg _) k_top
  have G:IntegrableOn areaWeight (Ici (0:ℝ)):=Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi H
  have S:=((Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).2 G
  have E:(areaWeight ∘ fun t:ℝ↦ -t)=areaWeight:=by ext t;simp [areaWeight,h,cosh_neg]
  rw [E] at S
  have T:IntegrableOn areaWeight (Iic (0:ℝ)):=by convert S using 1;ext t;simp
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  exact ⟨T,H⟩
theorem actual_weight_mass:(∫t:ℝ,areaWeight t)=2:=by
  have H:=integral_of_hasDerivAt_of_tendsto (fun t↦k_jet t) weight_int k_bot k_top
  norm_num at H;exact H

def sigmaBump(n:ℕ):ContDiffBump (0:ℝ) where
  rIn:=(n:ℝ)+1
  rOut:=(n:ℝ)+2
  rIn_pos:=by positivity
  rIn_lt_rOut:=by linarith
def sigma(n:ℕ)(t:ℝ):ℝ:=sigmaBump n t
lemma sigma_bounds(n:ℕ)(t:ℝ):0 ≤ sigma n t ∧ sigma n t ≤ 1:=
  ⟨(sigmaBump n).nonneg,(sigmaBump n).le_one⟩
lemma sigma_smooth(n:ℕ):ContDiff ℝ 1 (sigma n):=(sigmaBump n).contDiff
lemma sigma_zero(n:ℕ){t:ℝ}(T:(n:ℝ)+2 ≤ |t|):sigma n t=0:=by
  apply (sigmaBump n).zero_of_le_dist
  simpa [sigmaBump,Real.dist_eq] using T
lemma sigma_one(n:ℕ){t:ℝ}(T:|t| ≤ (n:ℝ)+1):sigma n t=1:=by
  apply (sigmaBump n).one_of_mem_closedBall
  simpa [sigmaBump,Metric.mem_closedBall,Real.dist_eq] using T
lemma sigma_limit(t:ℝ):Tendsto (fun n:ℕ↦sigma n t) atTop (𝓝 1):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop |t|)] with n N
  exact (sigma_one n (by linarith)).symm
def profileArea(n:ℕ):ℝ:=∫t,areaWeight t*sigma n t
lemma profile_int(n:ℕ):Integrable (fun t:ℝ↦areaWeight t*sigma n t):=by
  apply weight_int.mono' (((by unfold areaWeight h;fun_prop (disch:=intro x;exact (cosh_pos x).ne' ) :Continuous areaWeight).mul (sigma_smooth n).continuous).aestronglyMeasurable)
  exact Eventually.of_forall (fun t↦by
    change ‖areaWeight t*sigma n t‖ ≤ areaWeight t
    have H:0≤areaWeight t:=sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg H (sigma_bounds n t).1)]
    exact mul_le_of_le_one_right H (sigma_bounds n t).2)
theorem profile_limit:Tendsto profileArea atTop (𝓝 2):=by
  rw [←actual_weight_mass]
  apply tendsto_integral_filter_of_dominated_convergence areaWeight
    (Eventually.of_forall (fun n↦(profile_int n).aestronglyMeasurable)) ?_ weight_int ?_
  · filter_upwards with n
    exact Eventually.of_forall (fun t↦by
      have H:0≤areaWeight t:=sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg H (sigma_bounds n t).1)]
      exact mul_le_of_le_one_right H (sigma_bounds n t).2)
  · exact Eventually.of_forall (fun t↦by simpa using (sigma_limit t).const_mul (areaWeight t))
#print axioms actual_weight_mass
#print axioms profile_limit
end AdS5CFT4.Localization.NearBPSCusp
