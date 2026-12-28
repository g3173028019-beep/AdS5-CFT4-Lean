import AdS5CFT4.Gauge.JanusDisplacementProjection
import Mathlib.MeasureTheory.Integral.Prod
/-! Actual normal momentum integral after a three-parameter local
Taylor subtraction at s0>0. Fubini is absolutely justified before
the cutoff is removed. No distributional product at the interface. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusDisplacement
open Real Filter Set MeasureTheory
open scoped Topology Interval
def work(s k u:ℝ):ℝ:=logKernel (k^2+u)+(s-u)*logD (k^2+u)+(s-u)^2/2*logDD (k^2+u)
def remainder(s0 s k:ℝ):ℝ:=work s k s-work s k s0
def cell(s k u:ℝ):ℝ:=(s-u)^2/(k^2+u)
theorem work_jet {u:ℝ}(hu:0<u)(s k:ℝ):HasDerivAt (work s k) (cell s k u) u:=by
  have hp:0<k^2+u:=by positivity
  obtain ⟨A,B,C⟩:=log_jet hp
  have R:HasDerivAt (fun v:ℝ=>k^2+v) 1 u:=by simpa using (hasDerivAt_id' u).const_add (k^2) |>.congr_of_eventuallyEq (Eventually.of_forall fun _=>by ring)
  have H:HasDerivAt (fun v:ℝ=>s-v) (-1) u:=by simpa using (hasDerivAt_const u s).fun_sub (hasDerivAt_id' u)
  convert ((A.comp u R).add (H.mul (B.comp u R))).add ((H.pow 2 |>.div_const 2).mul (C.comp u R)) using 1
  · rfl
  · unfold cell logDDD
    simp only [mul_one,Function.comp_apply,Pi.pow_apply]
    ring
theorem remainder_integral {s0 s:ℝ}(h0:0<s0)(hs:s0≤s)(k:ℝ):
    remainder s0 s k=∫u in s0..s,cell s k u:=by
  have I:IntervalIntegrable (cell s k) volume s0 s:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    unfold cell
    exact (show Continuous (fun u:ℝ=>(s-u)^2) by fun_prop).continuousOn.div
      (show Continuous (fun u:ℝ=>k^2+u) by fun_prop).continuousOn (fun u hu=>ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg k) (h0.trans_le hu.1)))
  unfold remainder
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ I
  intro u hu
  rw [uIcc_of_le hs] at hu
  exact work_jet (h0.trans_le hu.1) s k
theorem absolute_cell {s0 s:ℝ}(h0:0<s0)(hs:s0≤s):
    Integrable (fun p:ℝ×ℝ=>cell s p.1 p.2) (volume.prod (volume.restrict (Ioc s0 s))) :=by
  have C:Integrable (fun _:ℝ=>(s-s0)^2) (volume.restrict (Ioc s0 s)):=integrable_const _
  have M:Integrable (fun p:ℝ×ℝ=>(1/(p.1^2+s0))*((s-s0)^2:ℝ))
      (volume.prod (volume.restrict (Ioc s0 s))):=
    (normal_integral h0).1.mul_prod C
  apply M.mono'
  · exact (show Measurable (fun p:ℝ×ℝ=>cell s p.1 p.2) by unfold cell;fun_prop).aestronglyMeasurable
  · have M0:∀ᵐp:ℝ×ℝ ∂(volume.prod (volume.restrict (Ioc s0 s))),p.2∈Ioc s0 s:=by
      apply (Measure.ae_prod_iff_ae_ae (measurable_snd (measurableSet_Ioc : MeasurableSet (Ioc s0 s)))).2
      exact Eventually.of_forall fun k=>ae_restrict_mem (μ:=volume) measurableSet_Ioc
    filter_upwards [M0] with p hp
    have P:p.2∈Ioc s0 s:=hp
    have Q:0<p.2:=h0.trans P.1
    have D:0<p.1^2+p.2:=by positivity
    have A:(s-p.2)^2≤(s-s0)^2:=pow_le_pow_left₀ (sub_nonneg.mpr P.2) (by linarith [P.1]) 2
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold cell;positivity)]
    unfold cell
    calc
      _≤(s-s0)^2/(p.1^2+p.2):=div_le_div_of_nonneg_right A D.le
      _≤(s-s0)^2/(p.1^2+s0):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [P.1])
      _=_:=by ring
def rootKernel(s:ℝ):ℝ:=(8/15)*s^2*sqrt s
def rootD(s:ℝ):ℝ:=(4/3)*s*sqrt s
def rootDD(s:ℝ):ℝ:=2*sqrt s
def rootWork(s u:ℝ):ℝ:=rootKernel u+(s-u)*rootD u+(s-u)^2/2*rootDD u
theorem rootWork_jet {u:ℝ}(hu:0<u)(s:ℝ):
    HasDerivAt (rootWork s) ((s-u)^2/(2*sqrt u)) u:=by
  obtain ⟨A,B,C⟩:=power_jet hu
  have P:HasDerivAt rootKernel (rootD u) u:=by
    convert A.const_mul (8/15) using 1
    · funext x;unfold rootKernel;ring
    · unfold rootD;ring
  have Q:HasDerivAt rootD (rootDD u) u:=by
    convert B.const_mul (8/15) using 1
    · funext x;unfold rootD;ring
    · unfold rootDD;ring
  have R:HasDerivAt rootDD (1/sqrt u) u:=by
    convert C.const_mul (8/15) using 1
    · funext x;unfold rootDD;ring
    · ring
  have H:HasDerivAt (fun v:ℝ=>s-v) (-1) u:=by simpa using (hasDerivAt_const u s).fun_sub (hasDerivAt_id' u)
  convert (P.add (H.mul Q)).add ((H.pow 2 |>.div_const 2).mul R) using 1
  · rfl
  · simp only [Pi.pow_apply];ring
theorem actual_subtracted_projection {s0 s:ℝ}(h0:0<s0)(hs:s0≤s):
    Integrable (remainder s0 s) ∧
    (∫k:ℝ,remainder s0 s k/(2*π))=rootWork s s-rootWork s s0:=by
  have I:=absolute_cell h0 hs
  have E:(remainder s0 s)=fun k=>∫u,cell s k u ∂volume.restrict (Ioc s0 s):=by
    funext k;rw [remainder_integral h0 hs,intervalIntegral.integral_of_le hs]
  rw [E]
  refine ⟨I.integral_prod_left,?_⟩
  rw [integral_div,integral_integral_swap (f:=fun k u=>cell s k u) I,←intervalIntegral.integral_of_le hs]
  have J:∀u∈Icc s0 s,(∫k:ℝ,cell s k u)/(2*π)=(s-u)^2/(2*sqrt u):=by
    intro u hu
    have U:0<u:=h0.trans_le hu.1
    have P:(fun k:ℝ=>cell s k u)=fun k=>(s-u)^2*(1/(k^2+u)):=by funext k;unfold cell;ring
    rw [P,integral_const_mul,(normal_integral U).2]
    field_simp [pi_ne_zero,(sqrt_pos.2 U).ne'] <;>ring
  rw [←intervalIntegral.integral_div]
  have K:(∫u in s0..s,(∫k:ℝ,cell s k u)/(2*π))=∫u in s0..s,(s-u)^2/(2*sqrt u):=
    intervalIntegral.integral_congr (by
      intro u hu
      rw [uIcc_of_le hs] at hu
      exact J u hu)
  rw [K]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [uIcc_of_le hs] at hu
    exact rootWork_jet (h0.trans_le hu.1) s
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    exact (show Continuous (fun u:ℝ=>(s-u)^2) by fun_prop).continuousOn.div
      ((continuous_sqrt.const_mul 2).continuousOn) (fun u hu=>mul_ne_zero (by norm_num) (sqrt_pos.2 (h0.trans_le hu.1)).ne')
#print axioms work_jet
#print axioms actual_subtracted_projection
end AdS5CFT4.Gauge.JanusDisplacement
