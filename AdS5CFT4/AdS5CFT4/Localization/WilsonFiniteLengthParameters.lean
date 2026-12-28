import AdS5CFT4.Localization.WilsonFiniteLengthChart
/-! Exact complementary modulus/turning scale binding. The
divergent period is renormalized in the actual moving ε chart. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength
local notation "posZero" => 𝓝[>] (0:ℝ)

def hPref(e a:ℝ):ℝ:=Real.sqrt (1-e)/P e a

lemma valid_eventual{a:ℝ}(A:1≤a):∀ᶠ e in posZero,Valid e a:=by
  have H:0<a:=zero_lt_one.trans_le A
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.2 H))] with e E U
  exact ⟨A,E,(lt_div_iff₀ H).1 (by simpa [one_div] using U)⟩

lemma P_limit(a:ℝ):Tendsto (fun e=>P e a) posZero (𝓝 1):=by
  have H:Continuous (fun e=>P e a):=by unfold P;fun_prop
  have J:Tendsto (fun e=>P e a) posZero (𝓝 (P 0 a)):=H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [P] using J
lemma P_slope{a:ℝ}(A:1≤a):Tendsto (fun e=>(P e a-1)/e) posZero (𝓝 ((a-1)/2)):=by
  have C:Tendsto (fun _:ℝ=>a-1) posZero (𝓝 (a-1)):=tendsto_const_nhds
  have H:=C.div ((P_limit a).add_const 1) (by norm_num : (1:ℝ)+1≠0)
  change Tendsto (fun e:ℝ=>(a-1)/(P e a+1)) posZero (𝓝 ((a-1)/(1+1))) at H
  norm_num at H
  apply H.congr'
  filter_upwards [valid_eventual A] with e V
  have J:P e a+1≠0:=by positivity [P_pos V]
  field_simp [J,(e_pos V).ne']
  nlinarith [P_sq V]

lemma comp_ratio{a:ℝ}(A:1≤a):Tendsto (fun e=>compD e a/e) posZero (𝓝 (2*a-1)):=by
  have C:ContinuousAt (fun e:ℝ=>(2*a-1)/(1+e*(a-1))) 0:=continuousAt_const.div
    ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt) (show 1+0*(a-1)≠0 by norm_num)
  have H:Tendsto (fun e:ℝ=>(2*a-1)/(1+e*(a-1))) posZero (𝓝 ((2*a-1)/(1+0*(a-1)))):=C.tendsto.mono_left nhdsWithin_le_nhds
  simp only [zero_mul,add_zero,div_one] at H
  apply H.congr'
  filter_upwards [valid_eventual A] with e V
  unfold compD
  field_simp [(e_pos V).ne']
  <;>ring

lemma comp_tendsto{a:ℝ}(A:1≤a):Tendsto (fun e=>compD e a) posZero posZero:=by
  have C:ContinuousAt (fun e:ℝ=>compD e a) 0:=by
    unfold compD
    exact (continuous_id.mul continuous_const).continuousAt.div
      ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt) (show 1+0*(a-1)≠0 by norm_num)
  have H:Tendsto (fun e:ℝ=>compD e a) posZero (𝓝 (compD 0 a)):=C.tendsto.mono_left nhdsWithin_le_nhds
  have J:compD 0 a=0:=by simp [compD]
  rw [J] at H
  apply tendsto_nhdsWithin_iff.mpr ⟨H,?_⟩
  filter_upwards [valid_eventual A] with e V
  exact comp_pos V

lemma period_renormalized{a:ℝ}(A:1≤a):
    Tendsto (fun e=>K (compD e a)+Real.log e/2) posZero (𝓝 (Real.log 4-Real.log (2*a-1)/2)):=by
  have D:=K_log_limit.comp (comp_tendsto A)
  have J:0<2*a-1:=by linarith
  have H:=D.sub (((Real.continuousAt_log J.ne').tendsto.comp (comp_ratio A)).div_const 2)
  apply H.congr'
  filter_upwards [valid_eventual A] with e V
  change K (compD e a)+Real.log (compD e a)/2-Real.log (compD e a/e)/2=_
  rw [Real.log_div (comp_pos V).ne' (e_pos V).ne']
  ring

lemma e_K_zero{a:ℝ}(A:1≤a):Tendsto (fun e=>e*K (compD e a)) posZero (𝓝 0):=by
  have Z:Tendsto (fun e:ℝ=>e) posZero (𝓝 0):=nhdsWithin_le_nhds
  have H:=(Z.mul (period_renormalized A)).sub (mul_log_limit.div_const 2)
  simp only [zero_mul,zero_div,sub_zero] at H
  apply H.congr'
  exact Eventually.of_forall (fun e=>by change e*(K (compD e a)+Real.log e/2)-e*Real.log e/2=_;ring)

lemma hPref_eq{e a:ℝ}(V:Valid e a):hPref e a=(gam e*P e a)⁻¹:=by unfold hPref gam;rw [mul_inv_rev,inv_inv,div_eq_mul_inv];ring
lemma hPref_limit(a:ℝ):Tendsto (fun e=>hPref e a) posZero (𝓝 1):=by
  have H:ContinuousAt (fun e:ℝ=>Real.sqrt (1-e)) 0:=(Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
  have J:Tendsto (fun e:ℝ=>Real.sqrt (1-e)) posZero (𝓝 (Real.sqrt (1-0))) :=H.tendsto.mono_left nhdsWithin_le_nhds
  norm_num at J
  have H:=J.div (P_limit a) (by norm_num : (1:ℝ)≠0)
  change Tendsto (fun e=>hPref e a) posZero (𝓝 (1/1)) at H
  simpa only [div_one] using H
lemma hPref_slope{a:ℝ}(A:1≤a):Tendsto (fun e=>(hPref e a-1)/e) posZero (𝓝 (-a/2)):=by
  have C:ContinuousAt (fun e:ℝ=>Real.sqrt (1-e)) 0:=(Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
  have J:Tendsto (fun e:ℝ=>Real.sqrt (1-e)) posZero (𝓝 1):=by
    have H:Tendsto (fun e:ℝ=>Real.sqrt (1-e)) posZero (𝓝 (Real.sqrt (1-0))) :=C.tendsto.mono_left nhdsWithin_le_nhds
    simpa using H
  have N:Tendsto (fun _:ℝ=> -a) posZero (𝓝 (-a)):=tendsto_const_nhds
  have L:=N.div ((J.add (P_limit a)).mul (P_limit a)) (by norm_num : (1+1:ℝ)*1≠0)
  change Tendsto (fun e:ℝ=> -a/((Real.sqrt (1-e)+P e a)*P e a)) posZero (𝓝 (-a/((1+1)*1))) at L
  norm_num at L
  apply L.congr'
  filter_upwards [valid_eventual A] with e V
  have D:0<Real.sqrt (1-e):=Real.sqrt_pos.2 (sub_pos.2 (e_lt V))
  have Q:0<P e a:=P_pos V
  have R:0<Real.sqrt (1-e)+P e a:=add_pos D Q
  unfold hPref
  field_simp [(e_pos V).ne',Q.ne',R.ne']
  nlinarith [P_sq V,Real.sq_sqrt (sub_nonneg.2 (e_lt V).le)]

theorem s_log_limit{a:ℝ}(A:1≤a):
    Tendsto (fun e=>sHalf e a+Real.log e/2) posZero (𝓝 (Real.log 4-Real.log (2*a-1)/2)):=by
  have H:=((hPref_slope A).mul (e_K_zero A)).add (period_renormalized A)
  simp only [mul_zero,zero_add] at H
  apply H.congr'
  filter_upwards [valid_eventual A] with e V
  change (hPref e a-1)/e*(e*K (compD e a))+(K (compD e a)+Real.log e/2)=_
  rw [(s_actual V).2,div_eq_mul_inv (K (compD e a)),←hPref_eq V]
  field_simp [(e_pos V).ne']
  ring

#print axioms s_log_limit
end AdS5CFT4.Localization.WilsonFiniteLength
