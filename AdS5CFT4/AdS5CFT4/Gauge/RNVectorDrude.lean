import AdS5CFT4.Gauge.RNVectorFinitePart
import AdS5CFT4.Gauge.RNVectorMaxwell
import AdS5CFT4.Gauge.RNVectorAbsorption

/-! # Genuine charged Drude weight after holographic renormalization
The pole is extracted from the original physical electric current with
the four-dimensional λ²A_source log(H/r) counterterm, and not by setting
λ=0 in a regulated expression. Scheme shifts λ² times a regular local
source do not contribute to the coefficient of 1/s. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter MeasureTheory AdS5CFT4.Moduli Black Charge
open scoped Topology
def counterterm (p:Params) (L H G:ℝ) (l:ℂ) (r:ℝ):=
  ((L/(16*Real.pi*G)*(H^2/L^3):ℝ):ℂ)*l^2*source p l*(Real.log (H/r):ℂ)
def subtractedJ (p:Params) (L H G a:ℝ) (l:ℂ) (r:ℝ):=electricCurrent p L H G a l r-counterterm p L H G l r
def normJ (L H G:ℝ):=L/(16*Real.pi*G)*(H^2/L^3)
def response (p:Params) (L H G:ℝ) (l:ℂ):= (normJ L H G:ℂ)*finiteK p l/(source p l/(L:ℂ))
def retardedSigma (p:Params) (L H G:ℝ) (s:ℂ):= -response p L H G (s*(L:ℂ)^2/H)/s
theorem small (p:Params):∀ᶠ l:ℂ in 𝓝 0,good p l ∧ ‖l‖≤1 ∧ ‖slope p l‖≤1 ∧ source p l≠0:=by
  have h:∀ᶠ l:ℂ in 𝓝 0, ‖l‖<1:=by exact continuous_norm.continuousAt.tendsto.eventually (Iio_mem_nhds (by norm_num : ‖(0:ℂ)‖<1))
  have sh:=((near_source p).1.norm).eventually (Iio_mem_nhds (by norm_num : ‖(0:BulkSound.S)‖<1))
  filter_upwards [near_zero p,h,sh,(near_source p).2.eventually_ne one_ne_zero] with l g n w s
  exact ⟨g,n.le,w.le,s⟩
theorem kernel_limit (p:Params):Tendsto (finiteK p) (𝓝 0) (𝓝 (-2*(beta p:ℂ))):=by
  have zb:IsBoundedUnder (·≤·) (𝓝 (0:ℂ)) (fun l=>‖finiteZ p l 0‖):=
    isBoundedUnder_of_eventually_le (a:=1+∫x in (0:ℝ)..1,major p x) (by filter_upwards [small p] with l h;exact uniform_finiteZ p h.1 h.2.1 h.2.2.1)
  have z:Tendsto (fun l:ℂ=>l) (𝓝 0) (𝓝 0):=tendsto_id
  have K:=z.zero_mul_isBoundedUnder_le (g:=fun l=>finiteZ p l 0) zb
  have t:=((near_source p).2.const_mul (-2*(beta p:ℂ))).sub K
  change Tendsto (fun z:ℂ=> -2*(beta p:ℂ)*source p z-z*finiteZ p z 0) _ _
  simpa only [mul_one,sub_zero,Pi.sub_apply] using t
theorem actual_boundary_response {L H G a:ℝ} (hL:0<L) (hH:0<H) (ht:0<Tcharged L H a):
    let p:=geometry L H a hL hH ht
    ∀ᶠ l:ℂ in 𝓝 0,Tendsto (fun r=>subtractedJ p L H G a l r/(potential p H l r/(L:ℂ))) atTop (𝓝 (response p L H G l)):=by
  intro p;filter_upwards [small p] with l g
  have x:Tendsto (fun r:ℝ=>H/r) atTop (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr;exact div_pos hH hr
  have fp:=(boundary_finite_part p g.1 g.2.1 g.2.2.1).comp x
  have V:=metric_UV p L H a l
  let c:ℂ:=(L/(16*Real.pi*G)*(2*a/L^3):ℝ)
  have t:=(fp.const_mul (normJ L H G:ℂ)).sub (V.const_mul c)
  simp only [mul_zero,sub_zero] at t
  have J:Tendsto (subtractedJ p L H G a l) atTop (𝓝 ((normJ L H G:ℂ)*finiteK p l)):=by
    apply t.congr';filter_upwards [eventually_ge_atTop H] with r hr
    change (normJ L H G:ℂ)*subK p l (H/r)-c*metricShift p L H a l r=_
    rw [subtractedJ,original_readout hL hH ht hr g.1];unfold subK counterterm c normJ;push_cast;ring
  exact J.div ((potential_UV p H l).div_const (L:ℂ)) (div_ne_zero g.2.2.2 (ofReal_ne_zero.mpr hL.ne'))
set_option maxHeartbeats 750000 in
theorem drude_weight {L H G a:ℝ} (hL:0<L) (hH:0<H) (hG:0<G) (ht:0<Tcharged L H a):
    let p:=geometry L H a hL hH ht
    Tendsto (fun s:ℂ=>s*retardedSigma p L H G s) (𝓝[≠] 0)
      (𝓝 ((rhoR L G a^2/(energyR L G H a+pressR L G H a):ℝ):ℂ)):=by
  intro p
  have nk:(L:ℂ)≠0:=ofReal_ne_zero.mpr hL.ne'
  have uq:=((kernel_limit p).const_mul (normJ L H G:ℂ)).div ((near_source p).2.div_const (L:ℂ)) (div_ne_zero one_ne_zero nk)
  have q:Tendsto (fun s:ℂ=>s*(L:ℂ)^2/H) (𝓝[≠] 0) (𝓝 0):=by
    have q0:Tendsto (fun s:ℂ=>s) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,zero_div] using (q0.mul_const ((L:ℂ)^2)).div_const (H:ℂ)
  have ans:-(normJ L H G:ℂ)*(-2*(beta p:ℂ))/(1/(L:ℂ))=((rhoR L G a^2/(energyR L G H a+pressR L G H a):ℝ):ℂ):=by
    have z:= (thermo_factor hL hH hG a).2
    have b:= (lapse_chart hL hH ht hH).2
    change 1-beta p*1^2=1-screen (horizonM L H a) a/H^2 at b
    have eq:beta p=screen (horizonM L H a) a/H^2:=by linarith
    rw [←z,eq];unfold normJ;push_cast;field_simp [nk,ofReal_ne_zero.mpr hH.ne'] <;>ring
  rw [←ans,neg_mul,neg_div]
  apply (uq.neg.comp q).congr';filter_upwards [self_mem_nhdsWithin] with s h
  change -response p L H G (s*(L:ℂ)^2/H)=s*(-response p L H G _/s)
  field_simp [show s≠0 from h]
#print axioms actual_boundary_response
#print axioms drude_weight
end AdS5CFT4.Gauge.RNVector.Hot
