import AdS5CFT4.Gauge.MagneticHorizonOscillation
import Mathlib.Analysis.Calculus.FDeriv.Extend
/-! # Removal of pure-Compact.phase oscillations at a nonextremal EF horizon
L'Hôpital is used separately on the two real components, not as an
unjustified complex-variable rule. A unit oscillatory factor need not
converge to preserve a little-o bound. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.HorizonMass
open MagneticHot Compact Complex Set Filter
open scoped Topology
private theorem mapDiv (P:ℂ→L[ℝ]ℝ) (z:ℂ) (r:ℝ):P (z/(r:ℂ))=P z/r:=by
  rw [div_eq_mul_inv,mul_comm,←ofReal_inv,←Complex.real_smul,map_smul];simp [div_eq_mul_inv,mul_comm]
private theorem tiny2 {F D:ℝ→ℂ} (p:∀r,0<r→HasDerivAt F (D r) r)
    (h:Tendsto F (𝓝[>] 0) (𝓝 0)) (d:Tendsto (fun r=>D r/(r:ℂ)) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r=>F r/(r:ℂ)^2) (𝓝[>] 0) (𝓝 0):=by
  have component (P:ℂ→L[ℝ]ℝ):Tendsto (fun r=>P (F r/(r:ℂ)^2)) (𝓝[>] 0) (𝓝 0):=by
    have j:Tendsto (fun r=>P (D r)/(2*r)) (𝓝[>] 0) (𝓝 0):=by
      have q:=((P.continuous.tendsto 0).comp d).div_const 2;rw [map_zero,zero_div] at q;apply q.congr'
      filter_upwards with r;change P (D r/(r:ℂ))/2=P (D r)/(2*r);rw [mapDiv];ring
    have v:=(HasDerivAt.lhopital_zero_right_on_Ioo (a:=(0:ℝ)) (b:=1) zero_lt_one
      (f:=fun t=>P (F t)) (g:=fun t:ℝ=>t^2) (g':=fun t=>2*t) (fun r hr=>P.hasFDerivAt.comp_hasDerivAt r (p r hr.1))
      (fun r _=>by convert (hasDerivAt_id' r).fun_pow 2 using 1 <;>simp) (fun r hr=>mul_ne_zero (by norm_num) hr.1.ne')
      (by simpa only [map_zero,Function.comp_def] using (P.continuous.tendsto 0).comp h)
      (by simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).pow 2) j)
    apply v.congr';filter_upwards with r;change P (F r)/r^2=P (F r/(r:ℂ)^2);rw [←ofReal_pow,mapDiv]
  have X:=Complex.continuous_ofReal.tendsto 0
  have C:=(X.comp (component reCLM)).add ((X.comp (component imCLM)).mul_const Complex.I)
  simpa [Function.comp_def,Complex.re_add_im] using C
private theorem unit_zero (m:Warp) (ω:ℝ) (f:ℝ→ℂ):
    Tendsto (fun r=>Compact.phase m (2*freq ω) r*f r) (𝓝[>] 0) (𝓝 0) ↔ Tendsto f (𝓝[>] 0) (𝓝 0):=by
  calc
    _ ↔ Tendsto (fun r=>‖Compact.phase m (2*freq ω) r*f r‖) (𝓝[>] 0) (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero
    _ ↔ Tendsto (fun r=>‖f r‖) (𝓝[>] 0) (𝓝 0):=by simp only [norm_mul,unit_phase,one_mul]
    _ ↔ _:=tendsto_zero_iff_norm_tendsto_zero.symm
theorem reduced_limit {m:Warp} {B ω:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel)
    (small:Near (coeff bg H u c) (freq ω)):let C:=coeff bg H u c;let s:=freq ω
    Tendsto (fun r=>reduced C m c s r/(r:ℂ)^2) (𝓝[>] 0) (𝓝 (correction m c B s)):=by
  intro C s;let d:=correction m c B s
  have rSq:Tendsto (fun r:ℝ=>d*(r:ℂ)^2) (𝓝[>] 0) (𝓝 0):=by
    simpa using (((continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).pow 2).const_mul d
  have a:Tendsto (oscillating C m c B s) (𝓝[>] 0) (𝓝 0):=by
    apply (unit_zero m ω _).2;simpa only [sub_zero] using (reduced0 bg H u c small).sub rSq
  have b:Tendsto (fun r=>Compact.phase m (2*s) r*(r:ℂ)*forcing C m c B s r/(r:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    apply ((unit_zero m ω _).2 (force0 (ω:=ω) bg H u c)).congr';filter_upwards [self_mem_nhdsWithin] with r (hr:0<r)
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne'];rfl
  have E:=tiny2 (fun r hr=>errorD bg H u c hr small) a b
  have F:Tendsto (fun r=>Compact.phase m (2*s) r*(reduced C m c s r/(r:ℂ)^2-d)) (𝓝[>] 0) (𝓝 0):=by
    apply E.congr';filter_upwards [self_mem_nhdsWithin] with r (hr:0<r)
    unfold oscillating;change _= _*(_-correction m c B s);field_simp [Complex.ofReal_ne_zero.mpr hr.ne'] <;>ring
  exact (tendsto_sub_nhds_zero_iff).mp ((unit_zero m ω _).1 F)
theorem radial_ef_jet {m:Warp} {B ω:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel)
    (small:Near (coeff bg H u c) (freq ω)):let C:=coeff bg H u c;let s:=freq ω
    Tendsto (fun r=>deriv (amplitude C s) r/(r:ℂ)) (𝓝[>] 0) (𝓝 (correction m c B s/(((deriv m.n (0:ℝ):ℝ):ℂ)*k c m 0))):=by
  intro C s
  have n:=(Complex.continuous_ofReal.tendsto _).comp (lapse_limit H)
  have K:=(Complex.continuous_ofReal.tendsto _).comp ((kj c H.regular.2.1 H.regular.2.2).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have e:=(reduced_limit bg H u c small).div (n.mul K) (mul_ne_zero (ofReal_ne_zero.mpr H.positive.2.2.ne') (ofReal_ne_zero.mpr (kpos c H.positive.1 H.positive.2.1).ne'))
  apply e.congr';filter_upwards [self_mem_nhdsWithin] with r (pr:0<r)
  change reduced C m c s r/(r:ℂ)^2/(((m.n r/r:ℝ):ℂ)*(k c m r:ℂ))=deriv (amplitude C s) r/(r:ℂ)
  rw [reduced_eq bg H u c pr small];obtain ⟨n,z,w⟩:=bg.positive r pr;push_cast
  field_simp [ofReal_ne_zero.mpr n.ne',ofReal_ne_zero.mpr pr.ne',ofReal_ne_zero.mpr (kpos c z w).ne'];rfl
#print axioms radial_ef_jet
end AdS5CFT4.Gauge.MagneticShear.HorizonMass
