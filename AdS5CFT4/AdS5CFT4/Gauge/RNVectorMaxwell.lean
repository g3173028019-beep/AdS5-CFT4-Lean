import AdS5CFT4.Gauge.RNVectorOriginal

/-! # Both original linearized bulk constraints, after reconstruction
Differentiating the true Maxwell displacement cancels exactly the
12κ mass term against the normalizable metric shift. The mixed radial
Einstein source comes from the background electric field and δF_{vy};
the independent mixed temporal row is its radial derivative since
volume·F_{rv} is actually constant in the RN5 background. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter MeasureTheory AdS5CFT4.Moduli Black Charge
open scoped Topology
theorem all_vector_rows {L H G a r:ℝ} (hL:0<L) (hH:0<H) (ht:0<Tcharged L H a)
    (hr:H<r) {l:ℂ} (hg:good (geometry L H a hL hH ht) l):
    let p:=geometry L H a hL hH ht
    let A:=potential p H l
    let V:=metricShift p L H a l
    let s:=freq L H l
    HasDerivAt (electricCurrent p L H G a l) (((L/(16*Real.pi*G):ℝ):ℂ)*s*((r/L:ℝ):ℂ)*deriv A r) r ∧
    s*((r/L:ℝ):ℂ)^5*deriv V r = -((r/L:ℝ):ℂ)^3*(fluxE a r:ℝ)*(s*A r) ∧
    HasDerivAt (fun t:ℝ=>((t/L:ℝ):ℂ)^5*deriv V t) (-((r/L:ℝ):ℂ)^3*(fluxE a r:ℝ)*deriv A r) r:=by
  intro p B V s
  have pr:=hH.trans hr
  let x:ShearVolterra.Seg:=⟨H/r,(div_pos hH pr).le,(div_le_one pr).mpr hr.le⟩
  have nL:(L:ℂ)≠0:=ofReal_ne_zero.mpr hL.ne'
  have nH:(H:ℂ)≠0:=ofReal_ne_zero.mpr hH.ne'
  have nr:(r:ℂ)≠0:=ofReal_ne_zero.mpr pr.ne'
  have v:=metric_Einstein p (L:=L) hH a l pr
  have d:=original_A p H l pr
  have eqV: (fun t:ℝ=>((t/L:ℝ):ℂ)^5*deriv V t)=ᶠ[𝓝 r] (fun t=> -(2*a/L^3:ℝ)*B t):=by
    filter_upwards [eventually_gt_nhds pr] with t hp
    rw [show deriv V t= -2*(a:ℂ)*(L:ℂ)^2*B t/(t:ℂ)^5 from (metric_Einstein p hH a l hp).deriv]
    push_cast;field_simp [nL,ofReal_ne_zero.mpr hp.ne'] <;>ring
  refine ⟨?_,?_,?_⟩
  · have e:(electricCurrent p L H G a l)=ᶠ[𝓝 r] (fun t:ℝ=>((L/(16*Real.pi*G):ℝ):ℂ)*(((H^2/L^3:ℝ):ℂ)*K p l (H/t)-((2*a/L^3:ℝ):ℂ)*V t)):=by
      filter_upwards [eventually_gt_nhds hr] with t h;exact original_readout hL hH ht h.le hg
    have k:=(flux_deriv p hg x (div_pos hH pr)).scomp r (drv_x H pr)
    apply HasDerivAt.congr_of_eventuallyEq _ e
    apply (((k.const_mul ((H^2/L^3:ℝ):ℂ)).sub (v.const_mul ((2*a/L^3:ℝ):ℂ))).const_mul ((L/(16*Real.pi*G):ℝ):ℂ)).congr_deriv
    rw [show deriv B r=_ from d.deriv]
    dsimp only [s,freq,B,potential,p,geometry,x,Complex.real_smul];push_cast;field_simp [nL,nH,nr] <;>ring
  · rw [show deriv V r=_ from v.deriv];unfold B fluxE;push_cast;field_simp [nL,nr] <;>ring
  · apply HasDerivAt.congr_of_eventuallyEq _ eqV
    apply (d.differentiableAt.hasDerivAt.const_mul (-((2*a/L^3:ℝ):ℂ))).congr_deriv
    unfold fluxE B;push_cast;field_simp [nL,nr] <;>ring
#print axioms all_vector_rows
end AdS5CFT4.Gauge.RNVector.Hot
