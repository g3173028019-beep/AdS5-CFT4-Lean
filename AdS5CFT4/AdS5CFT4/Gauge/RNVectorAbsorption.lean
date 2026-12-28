import AdS5CFT4.Gauge.RNVectorOriginal

/-! # Finite density: noncoherent DC conductivity of the RN5 current
Take the boundary limit of the measured electric flux at fixed nonzero
real frequency first. The regular small-frequency ingoing family is then
sent to zero frequency. The static thermal factor is squared because it
is an amplitude and the observable is a power. Translation invariance
also allows a separate Drude distribution at zero, not counted here. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter MeasureTheory AdS5CFT4.Moduli Black Charge
open scoped Topology ComplexConjugate
def physicalΩ (L H w:ℝ):=w*H/L^2
def optical (p:Params) (L H G a w r:ℝ):=
  (electricCurrent p L H G a (-I*w) r/((potential p H (-I*w) r)/(L:ℂ))).im/physicalΩ L H w
def regularAC (p:Params) (L H G w:ℝ):=H*L/(16*Real.pi*G)*(U p 1)^2/normSq (source p (-I*w))
theorem constant_flux (p:Params) {w:ℝ} (hg:good p (-I*w)) {x:ℝ} (px:0<x) (x1:x≤1):
    power p (-I*w) x=w*U p 1^2:=by
  have d (t:ℝ) (pt:0<t) (ht:t≤1):HasDerivAt (power p (-I*w)) 0 t:=power_deriv p hg ⟨t,pt.le,ht⟩ pt
  have c:=constant_of_has_deriv_right_zero (a:=x) (b:=1) (f:=power p (-I*w))
    (fun t ht=>(d t (px.trans_le ht.1) ht.2).continuousAt.continuousWithinAt)
    (fun t ht=>(d t (px.trans_le ht.1) ht.2.le).hasDerivWithinAt)
  rw [←c 1 ⟨x1,le_rfl⟩]
  have sav:=init p (-I*w)
  have u:(U p 1)≠0:=(exterior p (x:=1) ⟨by norm_num,le_rfl⟩).1.ne'
  have h1:h p 1=0:=by unfold h;ring
  unfold power A K; rw [sav.1,sav.2,h1]
  simp [star_def,div_re,div_im,mul_re,mul_im,pow_two]
  field_simp [u] <;> ring
theorem potential_UV (p:Params) (H:ℝ) (l:ℂ):Tendsto (potential p H l) atTop (𝓝 (source p l)):=by
  have t:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have c:=(potential_deriv p l 0).continuousAt.tendsto.comp t
  have v:A p l 0=source p l:=valueA p l VectorShear.zero
  rw [v] at c;exact c
theorem measured_AC {L H G a w:ℝ} (hL:0<L) (hH:0<H) (ht:0<Tcharged L H a) (w0:w≠0)
    (hg:good (geometry L H a hL hH ht) (-I*w)) (nz:source (geometry L H a hL hH ht) (-I*w)≠0):
    let p:=geometry L H a hL hH ht
    Tendsto (optical p L H G a w) atTop (𝓝 (regularAC p L H G w)):=by
  intro p
  let l:ℂ:= -I*w
  let S:=source p l
  have uv:=potential_UV p H l
  have vs:=metric_UV p L H a l
  have sig:Tendsto (fun r:ℝ=>(metricShift p L H a l r/potential p H l r).im) atTop (𝓝 0):=by
    simpa only [zero_div,zero_im,Function.comp_def,Pi.div_apply] using continuous_im.continuousAt.tendsto.comp (vs.div uv nz)
  have sq:=continuous_normSq.continuousAt.tendsto.comp uv
  have zn:normSq S≠0:=mt normSq_eq_zero.mp nz
  let c:=H*L/(16*Real.pi*G)*U p 1^2
  let m:=L^2/(16*Real.pi*G)*(2*a/L^3)/physicalΩ L H w
  have targ: Tendsto (fun r:ℝ=>c/normSq (potential p H l r)-m*(metricShift p L H a l r/potential p H l r).im) atTop (𝓝 (regularAC p L H G w)):=by
    have k:=(tendsto_const_nhds (x:=c)).div sq zn |>.sub (sig.const_mul m)
    simpa [regularAC,c,l] using k
  apply targ.congr'
  filter_upwards [eventually_ge_atTop H,uv.eventually_ne nz] with r hr nr
  have pr:=hH.trans_le hr
  have pow:=constant_flux p hg (div_pos hH pr) ((div_le_one pr).mpr hr)
  have om:physicalΩ L H w≠0:=div_ne_zero (mul_ne_zero w0 hH.ne') (pow_ne_zero _ hL.ne')
  have sqr:normSq (potential p H l r)≠0:=mt normSq_eq_zero.mp nr
  let V:=potential p H l r;let M:=metricShift p L H a l r;let R:=K p l (H/r)
  have id:(R/V).im=w*(U p 1)^2/normSq V:=by
    change (star V*R).im=_ at pow
    rw [Complex.div_im,←pow];simp [star_def,mul_im];ring
  change c/normSq V-m*(M/V).im=(electricCurrent p L H G a l r/(V/(L:ℂ))).im/physicalΩ L H w
  rw [original_readout hL hH ht hr hg]
  change _=(((L/(16*Real.pi*G):ℝ):ℂ)*(((H^2/L^3:ℝ):ℂ)*R-((2*a/L^3:ℝ):ℂ)*M)/(V/(L:ℂ))).im/_
  rw [show (((L/(16*Real.pi*G):ℝ):ℂ)*(((H^2/L^3:ℝ):ℂ)*R-((2*a/L^3:ℝ):ℂ)*M)/(V/(L:ℂ)))=
    ((L*(L/(16*Real.pi*G))*(H^2/L^3):ℝ):ℂ)*(R/V)-((L*(L/(16*Real.pi*G))*(2*a/L^3):ℝ):ℂ)*(M/V) by push_cast;field_simp [show V≠0 from nr,ofReal_ne_zero.mpr hL.ne'] <;> ring]
  rw [sub_im];simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,id];unfold c m physicalΩ;field_simp [w0,hL.ne',hH.ne'] <;>ring
theorem dc_thermodynamics {L H G a:ℝ} (hL:0<L) (hH:0<H) (hG:0<G) (ht:0<Tcharged L H a):
    let p:=geometry L H a hL hH ht
    (∀ᶠ w:ℝ in 𝓝[≠] 0,Tendsto (optical p L H G a w) atTop (𝓝 (regularAC p L H G w))) ∧
    Tendsto (regularAC p L H G) (𝓝 0)
      (𝓝 (H*L/(16*Real.pi*G)*(Tcharged L H a*horizonEntropy L H G/(energyR L G H a+pressR L G H a))^2)):=by
  intro p
  have e:Tendsto (fun w:ℝ=>(-I*(w:ℂ))) (𝓝 0) (𝓝 0):=by simpa using (continuous_ofReal.continuousAt (x:=0)).tendsto.const_mul (-I)
  have uv:=(near_source p).2.comp e
  constructor
  · filter_upwards [self_mem_nhdsWithin,(e.eventually (near_zero p)).filter_mono nhdsWithin_le_nhds,
      (uv.eventually_ne one_ne_zero).filter_mono nhdsWithin_le_nhds] with w nw gr n
    exact measured_AC hL hH ht nw gr n
  · have n:=continuous_normSq.continuousAt.tendsto.comp uv
    rw [show normSq (1:ℂ)=1 by simp] at n
    have d:=(tendsto_const_nhds (x:=H*L/(16*Real.pi*G)*U p 1^2)).div n one_ne_zero
    have hh:U p 1=Tcharged L H a*horizonEntropy L H G/(energyR L G H a+pressR L G H a):=(lapse_chart hL hH ht hH).2.trans (thermo_factor hL hH hG a).1
    change Tendsto (fun w:ℝ=>(H*L/(16*Real.pi*G)*U p 1^2)/normSq (source p (-I*w))) _ _
    change Tendsto (fun w:ℝ=>(H*L/(16*Real.pi*G)*U p 1^2)/normSq (source p (-I*w))) _ (𝓝 ((H*L/(16*Real.pi*G)*U p 1^2)/1)) at d
    rw [div_one] at d; rw [←hh];exact d
#print axioms measured_AC
#print axioms dc_thermodynamics
end AdS5CFT4.Gauge.RNVector.Hot
