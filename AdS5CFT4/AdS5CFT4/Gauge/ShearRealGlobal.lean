import AdS5CFT4.Gauge.ShearRealGlobalChart
import Mathlib.Topology.Piecewise
/-! # One actual classical tensor on the entire black D3 exterior
The true UV and ingoing charts meet in the same physical canonical
variables. A vector-valued FTC verifies the original equation even
at the seam. Every real positive frequency has nonzero UV source and
positive normalized canonical absorptive limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology ComplexConjugate
abbrev exterior : Set ℝ:=Ioo (0:ℝ) 1
def globalField {ω:ℝ} {h:0<ω} (M:Scattering ω h) (s:ℝ):UP:=
   if s≤(narrow ω h).a then uvChart M s else horChart ω h s
theorem global_cont {ω:ℝ} {h:0<ω} (M:Scattering ω h):ContinuousOn (globalField M) exterior:=by
  let a:ℝ:=(narrow ω h).a
  change ContinuousOn ((Iic a).piecewise (uvChart M) (horChart ω h)) exterior
  apply ContinuousOn.piecewise
  · intro s hs
    have e:s=a:=frontier_Iic_subset a hs.2
    subst s;exact meet M
  · intro s hs;exact (uvChart_contAt M hs.1.1).continuousWithinAt
  · apply (horChart_cont ω h).mono
    intro s hs
    have ge:s∈Ici a:=by simpa only [compl_Iic,closure_Ioi] using hs.2
    exact ⟨ge,hs.1.2⟩
theorem physicalVector_cont {ω:ℝ} {W:ℝ→UP} (C:ContinuousOn W exterior):
    ContinuousOn (fun s=>physicalVector ω s (W s)) exterior:=by
  intro s hs
  have A:ContinuousAt W s:=(C s hs).continuousAt (isOpen_Ioo.mem_nhds hs)
  have R:ContinuousAt (fun t:ℝ=>t) s:=continuous_id.continuousAt
  have F0:Continuous black:=by unfold black;exact continuous_const.sub (continuous_id.pow 4)
  have F:ContinuousAt black s:=F0.continuousAt
  have f: black s≠0:=(bpos ⟨hs.1.le,hs.2⟩).ne'
  have r:s≠0:=hs.1.ne'
  let k:ℝ→ℝ:=fun t=>t^3/black t
  let z:ℝ→ℝ:=fun t=> -ω^2/(black t*t^3)
  have K:ContinuousAt k s:=(R.pow 3).div F f
  have Z:ContinuousAt z s:=continuousAt_const.div (F.mul (R.pow 3)) (mul_ne_zero f (pow_ne_zero 3 r))
  have KC:ContinuousAt (fun t:ℝ=>(k t:ℂ)) s:=Complex.continuous_ofReal.continuousAt.comp K
  have ZC:ContinuousAt (fun t:ℝ=>(z t:ℂ)) s:=Complex.continuous_ofReal.continuousAt.comp Z
  have P:ContinuousAt (fun t:ℝ=>((k t:ℂ)*(W t).2,(z t:ℂ)*(W t).1)) s:=(KC.mul A.snd).prodMk (ZC.mul A.fst)
  have E:(fun t:ℝ=>physicalVector ω t (W t))=(fun t:ℝ=>((k t:ℂ)*(W t).2,(z t:ℂ)*(W t).1)):=by
    funext t;unfold physicalVector k z;push_cast;rfl
  rw [E];exact P.continuousWithinAt
theorem derivative_join {m:ℝ} {W g:ℝ→UP} (hm:m∈exterior)
    (CW:ContinuousOn W exterior) (Cg:ContinuousOn g exterior)
    (L:∀s∈Ioo (0:ℝ) m,HasDerivAt W (g s) s)
    (R:∀s∈Ioo m (1:ℝ),HasDerivAt W (g s) s):
    ∀s∈exterior,HasDerivAt W (g s) s:=by
  intro s hs;rcases lt_trichotomy s m with l|l|l
  · exact L s ⟨hs.1,l⟩
  · subst s
    have G:ContinuousAt g m:=(Cg m hm).continuousAt (isOpen_Ioo.mem_nhds hm)
    have M:StronglyMeasurableAtFilter g (𝓝 m) volume:=ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun x hx=>(Cg x hx).continuousAt (isOpen_Ioo.mem_nhds hx)) m hm
    have D:=intervalIntegral.integral_hasDerivAt_right (a:=m) (b:=m) (by simp) M G
    apply (D.const_add (W m)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
    rcases le_total x m with le|le
    · have sub:Icc x m⊆exterior:=fun _ h=>⟨hx.1.trans_le h.1,h.2.trans_lt hm.2⟩
      have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le (CW.mono sub)
        (fun t ht=>L t ⟨hx.1.trans ht.1,ht.2⟩) ((Cg.mono sub).intervalIntegrable_of_Icc le)
      rw [intervalIntegral.integral_symm,e];abel
    · have sub:Icc m x⊆exterior:=fun _ h=>⟨hm.1.trans_le h.1,h.2.trans_lt hx.2⟩
      have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le (CW.mono sub)
        (fun t ht=>R t ⟨ht.1,ht.2.trans hx.2⟩) ((Cg.mono sub).intervalIntegrable_of_Icc le)
      rw [e];abel
  · exact R s ⟨l,hs.2⟩
theorem actual_global {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    ∀s∈exterior,HasDerivAt (globalField M) (physicalVector ω s (globalField M s)) s:=by
  let a:ℝ:=(narrow ω h).a
  let W:=globalField M
  let g:=fun s=>physicalVector ω s (W s)
  have C:=global_cont M
  have G:=physicalVector_cont (ω:=ω) C
  have hm:a∈exterior:=⟨band_a_pos _,(narrow ω h).ahi⟩
  apply derivative_join hm C G
  · intro s hs
    have e:W s=uvChart M s:=if_pos hs.2.le
    change HasDerivAt W (physicalVector ω s (W s)) s
    rw [e]
    apply (uvChart_d M hs).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs.2] with t ht;exact if_pos ht.le
  · intro s hs
    have e:W s=horChart ω h s:=if_neg hs.1.not_ge
    change HasDerivAt W (physicalVector ω s (W s)) s
    rw [e]
    apply (horChart_d h hs).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs.1] with t ht;exact if_neg (not_le.mpr ht)
theorem uv_ratio_filter (B:Band):Tendsto (fun s:ℝ=>s/B.a) (𝓝[>] 0) (𝓝[>] 0):=by
  have A:Tendsto (fun s:ℝ=>s) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using A.div_const B.a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s p
  exact div_pos p (band_a_pos B)
theorem global_source {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    Tendsto (fun s=>(globalField M s).1) (𝓝[>] (0:ℝ)) (𝓝 M.a):=by
  apply ((boundary_source M).comp (uv_ratio_filter (narrow ω h))).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrow ω h)))] with s p
  unfold globalField;rw [if_pos p.le] <;>rfl
theorem global_absorption {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    Tendsto (fun s=>((globalField M s).2/M.a).im) (𝓝[>] (0:ℝ)) (𝓝 (ω/‖M.a‖^2)) ∧ 0<ω/‖M.a‖^2:=by
  obtain ⟨C,P⟩:=source_normalized_absorption M
  refine ⟨?_,P⟩
  apply (C.comp (uv_ratio_filter (narrow ω h))).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (band_a_pos (narrow ω h)))] with s p
  unfold globalField;rw [if_pos p.le] <;>rfl
def futurePhaseInv (ω s:ℝ):ℂ:=Complex.exp (((-ω*T s:ℝ):ℂ)*I)
theorem future_envelope {ω:ℝ} {h:0<ω} (M:Scattering ω h):
    Tendsto (fun s=>futurePhaseInv ω s*(globalField M s).1) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  let B:=narrow ω h
  let q:=fun s:ℝ=>(s-B.a)/width B
  have Q:Tendsto q (𝓝[<] (1:ℝ)) (𝓝 1):=by
    have C:Continuous q:=(continuous_id.sub continuous_const).div_const _
    have e:q 1=1:=div_self (width_pos B).ne'
    simpa only [e] using (C.continuousAt (x:=(1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have N:Tendsto (envl ω h) (𝓝 (1:ℝ)) (𝓝 1):=by
    unfold envl
    simpa only [ingoing_horizon] using ((ext_cont (ingoing ω h)).continuousAt (x:=(1:ℝ))).tendsto
  have C:Continuous (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)):=Complex.continuous_ofReal.comp (continuous_id.mul Real.continuous_sqrt)
  have A:Tendsto (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1):=by
    simpa using (C.continuousAt (x:=(1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have K:=A.mul (N.comp Q);simp only [mul_one] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p a
  have r:=horCoord_rad (show s∈Ico B.a 1 from ⟨a.le,p⟩)
  unfold globalField;rw [if_neg a.not_ge]
  unfold horChart horPair tensor wave
  change (↑(s*Real.sqrt s):ℂ)*envl ω h (q s)=futurePhaseInv ω s*(↑(scale B (q s))*(phase ω B (q s)*envl ω h (q s)))
  have P:futurePhaseInv ω s=phase (-ω) B (q s):=by unfold futurePhaseInv phase q;rw [r]
  rw [P,show scale B (q s)=s*Real.sqrt s by unfold scale q;rw [r]]
  have E:phase (-ω) B (q s)*phase ω B (q s)=1:=by rw [phase_mul,neg_add_cancel,phase_zero]
  linear_combination -(↑(s*Real.sqrt s):ℂ)*envl ω h (q s)*E
def spectralPrefactor (L H G:ℝ):ℝ:=H^4/(16*π*G*L^5)
theorem physical_absorption {L H G Ω ω:ℝ} (l:0<L) (b:0<H) (g:0<G) (h:0<ω)
    (physicalω:ω=Ω*L^2/H) (M:Scattering ω h):
    Tendsto (fun s=>spectralPrefactor L H G*((globalField M s).2/M.a).im) (𝓝[>] (0:ℝ))
      (𝓝 (spectralPrefactor L H G*ω/‖M.a‖^2)) ∧ 0<spectralPrefactor L H G*ω/‖M.a‖^2:=by
  obtain ⟨C,P⟩:=global_absorption M
  have k:0<spectralPrefactor L H G:=by unfold spectralPrefactor;positivity
  refine ⟨?_,by rw [mul_div_assoc];exact mul_pos k P⟩
  convert C.const_mul (spectralPrefactor L H G) using 1 <;>ring
#print axioms actual_global
#print axioms future_envelope
#print axioms physical_absorption
end AdS5CFT4.Gauge.ShearSpectral.RealFrequency

