import AdS5CFT4.Gauge.ShearSpectralOnShell
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # True vacuum log, its scale anomaly, and the retarded subtraction
Read the canonical K₂ radial flux at TWO source frequencies at the SAME
UV regulator. The local Q² divergence and arbitrary Q⁴ contact cancel.
The remaining relative running is (Q⁴/4)log Q. Under the usual causal
continuation Q=−i(ω+i0⁺), real local contact terms do not affect ρ. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Set Filter AdS4CFT3.DistantDiskFLM.DiracBessel
open scoped Topology
def logSlope (x:ℝ):=(1-U x)/x^2
def running (x:ℝ):= -vacuumFlux x-1/(2*x^2)
theorem scale_slope : Tendsto logSlope (𝓝[>] 0) (𝓝 (1/4)):=by
  unfold logSlope
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun x=> -V x) (g':=fun x=>2*x)
  · filter_upwards [self_mem_nhdsWithin] with x (h:0<x);simpa using (vacuum_wave h).1.const_sub 1
  · filter_upwards with x;simpa using hasDerivAt_pow 2 x
  · filter_upwards [self_mem_nhdsWithin] with x (h:0<x);positivity
  · simpa using UV_vacuum.1.const_sub 1
  · have t:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using t.pow 2
  · have k:Tendsto (fun x=>x*bessel 1 x) (𝓝[>] 0) (𝓝 1):=by simpa [Gamma_one] using UV_coefficient (ν:=1) (by norm_num)
    have m:=k.div_const 4;apply m.congr';filter_upwards [self_mem_nhdsWithin] with x (h:0<x);unfold V;field_simp [h.ne'] <;>ring
theorem running_d {x:ℝ} (p:0<x):HasDerivAt running (logSlope x/x) x:=by
  have a:=(hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_pow 2 x).const_mul 2) (show 2*x^2≠0 by positivity)
  apply ((vacuumFlux_d p).neg.sub a).congr_deriv
  unfold logSlope w0;dsimp;field_simp [p.ne'] <;>ring
private theorem step_inc {s t:ℝ} (S:0<s) (lt:s<t):
    ∃c∈Icc s t,running t-running s=(log t-log s)*logSlope c:=by
  obtain ⟨c,hc,e⟩:=exists_ratio_hasDerivAt_eq_ratio_slope running (fun x=>logSlope x/x) lt
    (fun x hx=>(running_d (S.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx=>running_d (S.trans hx.1)) log (fun x=>1/x)
    (fun x hx=>(continuousAt_log (S.trans_le hx.1).ne').continuousWithinAt)
    (fun x hx=>by simpa [one_div] using hasDerivAt_log (S.trans hx.1).ne')
  refine ⟨c,Ioo_subset_Icc_self hc,?_⟩;field_simp [(S.trans hc.1).ne'] at e;linear_combination -e
private theorem step {s t:ℝ} (S:0<s) (T:0<t):
    ∃c∈uIcc s t,running t-running s=(log t-log s)*logSlope c:=by
  rcases lt_trichotomy s t with l|e|l
  · simpa only [uIcc_of_le l.le] using step_inc S l
  · subst t;exact ⟨s,left_mem_uIcc,by ring⟩
  · obtain ⟨c,h,e⟩:=step_inc T l;exact ⟨c,by rwa [uIcc_of_ge l.le],by linear_combination -e⟩
theorem log_ratio {Q:ℝ} (q:0<Q):
    Tendsto (fun s:ℝ=>running (Q*s)-running s) (𝓝[>] 0) (𝓝 (log Q/4)):=by
  let c (s:ℝ):=if h:0<s then Classical.choose (step h (mul_pos q h)) else 0
  have use {s:ℝ} (h:0<s):c s∈uIcc s (Q*s) ∧ running (Q*s)-running s=(log Q)*logSlope (c s):=by
    have a:=Classical.choose_spec (step h (mul_pos q h))
    dsimp only [c];rw [dif_pos h];refine ⟨a.1,?_⟩;calc _=(log (Q*s)-log s)*logSlope (Classical.choose (step h (mul_pos q h))):=a.2
                                        _=_:=congrArg (fun a:ℝ=>a*logSlope (Classical.choose (step h (mul_pos q h)))) (by rw [log_mul q.ne' h.ne',add_sub_cancel_right])
  have S:Tendsto (fun s:ℝ=>s) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have b:Tendsto c (𝓝[>] 0) (𝓝[>] 0):=by
    have upper:=S.add (S.const_mul Q);simp only [mul_zero,add_zero] at upper
    apply tendsto_nhdsWithin_iff.mpr
    have a:∀ᶠ s in 𝓝[>] 0,0<c s:=by filter_upwards [self_mem_nhdsWithin] with s (h:0<s);exact (lt_min h (mul_pos q h)).trans_le (use h).1.1
    refine ⟨squeeze_zero' (a.mono fun _ z=>z.le) ?_ upper,a⟩
    filter_upwards [self_mem_nhdsWithin] with s (h:0<s);exact (use h).1.2.trans (max_le (by linarith [mul_pos q h]) (by linarith))
  have v:=(scale_slope.comp b).const_mul (log Q)
  convert v.congr' (show (fun s=>log Q*((logSlope ∘ c) s))=ᶠ[𝓝[>] 0] (fun s=>running (Q*s)-running s) from by filter_upwards [self_mem_nhdsWithin] with s (h:0<s);exact (use h).2.symm) using 2 <;>ring
def vacuumRet (L G counter ω:ℝ):ℂ:=
  (L^3/(16*π*G):ℝ)*( (-Complex.I)*(ω:ℂ))^4*(Complex.log ((-Complex.I)*(ω:ℂ))/4+counter)
theorem vacuum_rho (L G a:ℝ) {ω:ℝ} (h:0<ω):
    -(vacuumRet L G a ω).im=L^3*ω^4/(128*G):=by
  let g:ℝ:=L^3/(16*π*G)
  change -(((g:ℂ)*((-Complex.I)*(ω:ℂ))^4*(Complex.log ((-Complex.I)*(ω:ℂ))/4+a)).im)=_
  have z:((-Complex.I)*(ω:ℂ))^4=((ω^4:ℝ):ℂ):=by rw [mul_pow];norm_num
  rw [z,Complex.log_mul_ofReal ω h (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero),Complex.log_neg_I]
  have im:((ω:ℂ)^4).im=0:=by rw [←Complex.ofReal_pow];rfl
  have re:((ω:ℂ)^4).re=ω^4:=by rw [←Complex.ofReal_pow];rfl
  simp [Complex.mul_im,Complex.mul_re,Complex.add_im,im,re]
  dsimp only [g];by_cases p:G=0
  · simp [p]
  · field_simp [p,pi_ne_zero] <;>ring
#print axioms log_ratio
#print axioms vacuum_rho
end AdS5CFT4.Gauge.ShearSpectral
