import AdS5CFT4.Protected.ExtremalThreeSchemes
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Moving boundary tests for the exact, unregulated extremal flux
The height-z source kernel is tested on a z-dependent function. This is
needed to evaluate normal derivatives before the boundary limit, instead
of inserting a distributional source into a singular product. -/
noncomputable section
namespace AdS5CFT4.Protected.Extreme
open Real MeasureTheory Filter Set Witten Witten.Contact
open scoped Topology
def moved (z:ℝ) (w v:E4):E4:=w-z • v
lemma convolve (d:ℝ) {z:ℝ} (hz:0<z) (w:E4) (f:E4→ℝ):
 (∫X,boundaryPeak d z w X*f X)=(∫v,unitShape d v*f (moved z w v)):=by
 let V:=fun v:E4=>unitShape d v*f (moved z w v)
 have e (a:E4):boundaryPeak d z w a*f a=z⁻¹^4*V (z⁻¹ • (w-a)):=by
   rw [boundaryPeak_dilation d hz];unfold V moved;rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul,sub_sub_cancel];ring
 simp_rw [e];rw [integral_const_mul,integral_sub_left_eq_self (fun v=>V (z⁻¹ • v)) volume w,
   Measure.integral_comp_inv_smul_of_nonneg volume V hz.le,show Module.finrank ℝ E4=4 by simp [E4,E],smul_eq_mul]
 field_simp [hz.ne'] <;> rfl
lemma moving_source {d:ℝ} (hd:2<d) (w:E4) (g:ℝ→E4→ℝ) (hm:∀z,0<z→Measurable (g z))
 {B V:ℝ} (hB:∀z,0<z→∀X,|g z X|≤B)
 (hv:∀u:E4,Tendsto (fun z=>g z (moved z w u)) (𝓝[>] 0) (𝓝 V)):
 Tendsto (fun z=>∫X,boundaryPeak d z w X*g z X) (𝓝[>] 0) (𝓝 V):=by
 have hi:Integrable (unitShape d):=(kernelShape_integrable 4 (d:=d) (by norm_num;linarith)).div_const _
 let L:=𝓝[>] (0:ℝ)
 let F:=fun z u=>unitShape d u*g z (moved z w u)
 have H:Tendsto (fun z=>∫u:E4,F z u) L (𝓝 (∫u:E4,unitShape d u*V)):=by
   apply tendsto_integral_filter_of_dominated_convergence (fun u:E4=>‖unitShape d u‖*B)
   · filter_upwards [self_mem_nhdsWithin] with z hz
     exact hi.aestronglyMeasurable.mul (((hm z hz).comp (by unfold moved;fun_prop)).aestronglyMeasurable)
   · filter_upwards [self_mem_nhdsWithin] with z hz
     exact ae_of_all _ (fun u=>by unfold F;rw [norm_mul];exact mul_le_mul_of_nonneg_left (hB z hz _) (norm_nonneg _))
   · exact hi.norm.mul_const B
   · exact ae_of_all _ (fun u=>(hv u).const_mul _)
 rw [integral_mul_const,unitShape_integral hd,one_mul] at H
 apply H.congr';filter_upwards [self_mem_nhdsWithin] with z hz using (convolve d hz w (g z)).symm
lemma peak_test_integrable {d z:ℝ} (hd:2<d) (hz:0<z) (w:E4) (f:E4→ℝ)
 (hm:Measurable f) {B:ℝ} (bd:∀X,|f X|≤B):Integrable (fun X=>boundaryPeak d z w X*f X):=by
 have h:Integrable (boundaryPeak d z w):=Integrable.of_integral_ne_zero (by rw [boundaryPeak_integral hd hz];norm_num)
 exact h.mul_bdd hm.aestronglyMeasurable (ae_of_all _ bd)
def short (k z:ℝ) (X x:E4):ℝ:=(dist X x^2+z^2)^(-k)
def frac (z:ℝ) (X x:E4):ℝ:=z^2/(dist X x^2+z^2)
def test (q r:ℝ) (x y:E4) (χ:E4→ℝ) (z:ℝ) (X:E4):ℝ:=
 χ X*short r z X x*short q z X y
def value (q r:ℝ) (x y w:E4) (χ:E4→ℝ):ℝ:=χ w*short r 0 w x*short q 0 w y
lemma frac_range {z:ℝ} (hz:0<z) (X x:E4):0≤frac z X x ∧ frac z X x≤1:=by
 unfold frac;have hn:0<dist X x^2+z^2:=by positivity
 constructor
 · positivity
 · apply (div_le_one hn).mpr;linarith [sq_nonneg (dist X x)]
lemma test_bound {q r e B:ℝ} (hq:0≤q) (hr:0≤r) (he:0<e) (x y:E4) (χ:E4→ℝ)
 (bd:∀X,|χ X|≤B) (supp:∀X,χ X≠0→e≤dist X x^2 ∧ e≤dist X y^2)
 (z:ℝ) (hz:0<z) (X:E4):|test q r x y χ z X|≤B*e^(-r)*e^(-q):=by
 have hB:0≤B:=(abs_nonneg (χ X)).trans (bd X)
 by_cases h:χ X=0
 · simp [test,h];positivity
 · obtain ⟨hx,hy⟩:=supp X h
   have b (s:ℝ) (h0:0≤s) (v:E4) (hh:e≤dist X v^2):0≤short s z X v ∧ short s z X v≤e^(-s):=by
     unfold short;constructor
     · positivity
     · exact rpow_le_rpow_of_nonpos he (by linarith [sq_nonneg z]) (neg_nonpos.mpr h0)
   obtain ⟨a1,a2⟩:=b r hr x hx;obtain ⟨b1,b2⟩:=b q hq y hy
   simp only [test,abs_mul,abs_of_nonneg a1,abs_of_nonneg b1]
   gcongr;exact bd X
lemma moved_zero (w u:E4):Tendsto (fun z=>moved z w u) (𝓝[>] 0) (𝓝 w):=by
 have m:Continuous (fun z:ℝ=>moved z w u):=by unfold moved;fun_prop
 simpa [moved] using (m.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
lemma moved_frac (w u x:E4) (hx:w≠x):Tendsto (fun z=>frac z (moved z w u) x) (𝓝[>] 0) (𝓝 0):=by
 have m:ContinuousAt (fun z:ℝ=>frac z (moved z w u) x) 0:=by
   unfold frac moved;fun_prop (disch:=simp [hx])
 simpa [frac,moved] using m.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
lemma moved_test (q r:ℝ) (x y w u:E4) (χ:E4→ℝ) (hc:ContinuousAt χ w) (hx:w≠x) (hy:w≠y):
 Tendsto (fun z=>test q r x y χ z (moved z w u)) (𝓝[>] 0) (𝓝 (value q r x y w χ)):=by
 have m (k:ℝ) (v:E4) (h:w≠v):ContinuousAt (fun z:ℝ=>short k z (moved z w u) v) 0:=by
   unfold short moved;fun_prop (disch:=simp [h,dist_pos.mpr h])
 have a:=((hc.tendsto.comp (moved_zero w u)).mul ((m r x hx).tendsto.mono_left nhdsWithin_le_nhds)).mul
   ((m q y hy).tendsto.mono_left nhdsWithin_le_nhds)
 simpa only [test,value,moved,zero_smul,sub_zero,Function.comp_apply] using a
end AdS5CFT4.Protected.Extreme
#print axioms AdS5CFT4.Protected.Extreme.moving_source
