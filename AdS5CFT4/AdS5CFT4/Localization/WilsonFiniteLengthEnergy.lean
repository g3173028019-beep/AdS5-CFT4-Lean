import AdS5CFT4.Localization.WilsonFiniteLengthParameters
/-! Actual first finite-length energy correction (149–150).
The logarithmic terms cancel identically to order ε, leaving
a finite measured derivative; no formal matched-patch truncation. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength
local notation "posZero" => 𝓝[>] (0:ℝ)

def cancelD(e a:ℝ):ℝ:=(P e a-hPref e a-P e a*compD e a/2)/e

lemma cancelD_exact{e a:ℝ}(V:Valid e a):
    cancelD e a=e/(4*P e a*(1-e/2+Real.sqrt (1-e))) :=by
  have R:0<Real.sqrt (1-e):=Real.sqrt_pos.2 (sub_pos.2 (e_lt V))
  have U:0<1-e/2+Real.sqrt (1-e):=by nlinarith [e_lt V]
  have P':0<P e a:=P_pos V
  have J:P e a*(P e a-hPref e a-P e a*compD e a/2)=1-e/2-Real.sqrt (1-e):=by
    have H:P e a*hPref e a=Real.sqrt (1-e):=by unfold hPref;field_simp [P'.ne']
    have D: P e a^2*compD e a=e*(2*a-1):=(comp_relation V).1
    calc _=P e a^2-P e a*hPref e a-P e a^2*compD e a/2:=by ring
         _=_:=by rw [H,D,P_sq V];ring
  have K:(1-e/2-Real.sqrt (1-e))*(1-e/2+Real.sqrt (1-e))=e^2/4:=by
    nlinarith [Real.sq_sqrt (sub_nonneg.2 (e_lt V).le)]
  unfold cancelD
  apply (div_eq_div_iff (e_pos V).ne' (by positivity : 4*P e a*(1-e/2+Real.sqrt (1-e))≠0)).2
  calc
    _=4*(P e a*(P e a-hPref e a-P e a*compD e a/2))*(1-e/2+Real.sqrt (1-e)):=by ring
    _=_:=by rw [J,mul_assoc,K];ring

lemma cancel_K{a:ℝ}(A:1≤a):
    Tendsto (fun e=>cancelD e a*K (compD e a)) posZero (𝓝 0):=by
  have C:ContinuousAt (fun e:ℝ=>1-e/2+Real.sqrt (1-e)) 0:=by fun_prop
  have V:Tendsto (fun e:ℝ=>1-e/2+Real.sqrt (1-e)) posZero (𝓝 2):=by
    have W:Tendsto _ posZero (𝓝 (1-0/2+Real.sqrt (1-0))) :=C.tendsto.mono_left nhdsWithin_le_nhds
    norm_num at W
    exact W
  have H:=(e_K_zero A).div (((P_limit a).const_mul 4).mul V) (by norm_num)
  simp only [zero_div] at H
  apply H.congr'
  filter_upwards [valid_eventual A] with e U
  change e*K (compD e a)/(4*P e a*(1-e/2+Real.sqrt (1-e)))=_
  rw [cancelD_exact U]
  ring

lemma diff_actual{e a:ℝ}(V:Valid e a):
    (lScaled e a-sHalf e a+1)/e=
    cancelD e a*K (compD e a)-P e a*(compD e a/e)*((E (compD e a)-1)/compD e a-K (compD e a)/2)-(P e a-1)/e:=by
  rw [(l_actual V).2,(s_actual V).2,div_eq_mul_inv (K (compD e a)),←hPref_eq V]
  unfold cancelD
  field_simp [(e_pos V).ne',(comp_pos V).ne']
  ring

theorem diff_slope{a:ℝ}(A:1≤a):
    Tendsto (fun e=>(lScaled e a-sHalf e a+1)/e) posZero (𝓝 (1/4)):=by
  have H:=((cancel_K A).sub (((P_limit a).mul (comp_ratio A)).mul (E_log_cancel.comp (comp_tendsto A)))).sub (P_slope A)
  rw [show (0-1*(2*a-1)*(-1/4))-(a-1)/2=(1/4:ℝ) by ring] at H
  apply H.congr'
  filter_upwards [valid_eventual A] with e V
  exact (diff_actual V).symm

lemma diff_limit{a:ℝ}(A:1≤a):Tendsto (fun e=>lScaled e a-sHalf e a) posZero (𝓝 (-1)):=by
  have Z:Tendsto (fun e:ℝ=>e) posZero (𝓝 0):=nhdsWithin_le_nhds
  have H:=((diff_slope A).mul Z).sub_const 1
  simp only [mul_zero,zero_sub] at H
  apply H.congr'
  filter_upwards [valid_eventual A] with e V
  change (lScaled e a-sHalf e a+1)/e*e-1=_
  field_simp [(e_pos V).ne']
  ring

lemma s_exp{a:ℝ}(A:1≤a):Tendsto (fun e=>e*Real.exp (2*sHalf e a)) posZero (𝓝 (16/(2*a-1))):=by
  have H:=Real.continuous_exp.continuousAt.tendsto.comp ((s_log_limit A).const_mul 2)
  have D:0<2*a-1:=by linarith
  have E':Real.exp (2*(Real.log 4-Real.log (2*a-1)/2))=16/(2*a-1):=by
    rw [show 2*(Real.log 4-Real.log (2*a-1)/2)=2*Real.log 4-Real.log (2*a-1) by ring,
      Real.exp_sub,show 2*Real.log 4=Real.log 4+Real.log 4 by ring,Real.exp_add,Real.exp_log (by norm_num:0<(4:ℝ)),Real.exp_log D]
    norm_num
  rw [E'] at H
  apply H.congr'
  filter_upwards [valid_eventual A] with e V
  change Real.exp (2*(sHalf e a+Real.log e/2))=_
  rw [show 2*(sHalf e a+Real.log e/2)=2*sHalf e a+Real.log e by ring,Real.exp_add,Real.exp_log (e_pos V)]
  ring

lemma l_exp{a:ℝ}(A:1≤a):
    Tendsto (fun e=>e*Real.exp (2*lScaled e a)) posZero (𝓝 (16/(2*a-1)*Real.exp (-2))):=by
  have H:=(s_exp A).mul (Real.continuous_exp.continuousAt.tendsto.comp ((diff_limit A).const_mul 2))
  rw [show 2*(-1:ℝ)= -2 by norm_num] at H
  apply H.congr'
  exact Eventually.of_forall (fun e=>by
    change (e*Real.exp (2*sHalf e a))*Real.exp (2*(lScaled e a-sHalf e a))=_
    rw [mul_assoc,←Real.exp_add]
    congr 2
    ring)

theorem correction{a:ℝ}(A:1≤a):
    Tendsto (fun e=>4*(lScaled e a-sHalf e a+1)*Real.exp (2*lScaled e a)) posZero
      (𝓝 (16*Real.exp (-2)/(2*a-1))):=by
  have H:=((diff_slope A).const_mul 4).mul (l_exp A)
  rw [show 4*(1/4:ℝ)*(16/(2*a-1)*Real.exp (-2))=16*Real.exp (-2)/(2*a-1) by ring] at H
  apply H.congr'
  filter_upwards [valid_eventual A] with e V
  change (4*((lScaled e a-sHalf e a+1)/e))*(e*Real.exp (2*lScaled e a))=_
  field_simp [(e_pos V).ne'] <;> ring

#print axioms diff_slope
#print axioms correction
end AdS5CFT4.Localization.WilsonFiniteLength
