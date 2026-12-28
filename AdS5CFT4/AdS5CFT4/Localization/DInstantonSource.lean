import AdS5CFT4.Localization.DInstantonLink
/-! # Point charge tested against an arbitrary continuous ten-dimensional probe
A locally exact regularization only uniformizes the angular proof of the
limit; the final integral is the true unregulated geometric flux. In
particular 3/(2π⁵) times the raw bulk field has unit local source for −Δ. -/
open Real Filter MeasureTheory Metric Set Finset
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonSource
open DInstantonCoordinates DInstantonLink
def tested (a:X) (h:X→ℝ) (r:ℝ):=∫n:Nine, -normal a r n*h (ray a r n) ∂surface
private def safe (a:X) (r:ℝ) (n:Nine):=max (s a/2) (s (ray a r n))
private def reg (a:X) (r:ℝ) (n:Nine):=
  -(s a)^2*(4*r*innerT (ray a r n) n/(safe a r n)^3-8/(safe a r n)^2)
private theorem pos {a:X} (S:0<s a) (r:ℝ) (n:Nine):0<safe a r n:=(half_pos S).trans_le (le_max_left ..)
private theorem Cray (a:X):Continuous (fun p:ℝ×Nine ↦ray a p.1 p.2) := by
  apply continuous_pi;intro i;unfold ray;fun_prop
private theorem Cs (a:X):Continuous (fun p:ℝ×Nine ↦s (ray a p.1 p.2)) := by
  unfold s form;apply continuous_finsetSum;intro i _;exact continuous_const.mul (((continuous_apply i).comp (Cray a)).pow 2)
private theorem Creg {a:X} (S:0<s a):Continuous (fun p:ℝ×Nine ↦reg a p.1 p.2) := by
  have sp:Continuous (fun p:ℝ×Nine ↦safe a p.1 p.2):=continuous_const.max (Cs a)
  have ip:Continuous (fun p:ℝ×Nine ↦innerT (ray a p.1 p.2) p.2) := by
    unfold innerT;apply continuous_finsetSum;intro i _
    exact (continuous_const.mul ((continuous_apply i).comp (Cray a))).mul (((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal).comp continuous_snd)
  unfold reg;fun_prop (disch:=intro p;exact pow_ne_zero _ (pos S ..).ne')
theorem point_source {a:X} (S:0<s a) (h:X→ℝ) (C:Continuous h):
    Tendsto (tested a h) (𝓝[>] 0) (𝓝 ((2*π^5/3)*h a)) := by
  have T:Continuous (fun r:ℝ ↦∫n:Nine,reg a r n*h (ray a r n) ∂surface) := by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous (μ:=surface)
      (f:=fun r n ↦reg a r n*h (ray a r n)) ((Creg S).mul (C.comp (Cray a))) (s:=univ) isCompact_univ
  have V:(∫n:Nine,reg a 0 n*h (ray a 0 n) ∂surface)=2*π^5/3*h a := by
    have e (n:Nine):reg a 0 n=8 := by
      simp [reg,safe,max_eq_right (show s a/2≤s a by linarith)];field_simp [S.ne'] <;>ring
    simp only [e,ray0,integral_const,smul_eq_mul,area];ring
  have E:∀ᶠ r in 𝓝 (0:ℝ),∀ n∈(univ:Set Nine),s a/2<s (ray a r n):=by
    apply isCompact_univ.eventually_forall_of_forall_eventually (P:=fun r n ↦s a/2<s (ray a r n))
    intro n _
    have lt0:s a/2<s (ray a 0 n):=by rw [ray0];exact half_lt_self S
    exact ((Cs a).continuousAt (x:=((0:ℝ),n))).tendsto (Ioi_mem_nhds lt0)
  rw [←V];apply (T.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [E.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r er hr
  change 0<r at hr
  unfold tested;apply integral_congr_ae;filter_upwards with n
  have R:=er n (mem_univ n)
  rw [normal_regular n hr.ne' ((half_pos S).trans R).ne'];unfold reg safe;rw [max_eq_right R.le];ring
theorem unit_charge {a:X} (S:0<s a) (h:X→ℝ) (C:Continuous h):
    Tendsto (fun r ↦3/(2*π^5)*tested a h r) (𝓝[>] 0) (𝓝 (h a)) := by
  have H:=(point_source S h C).const_mul (3/(2*π^5))
  convert H using 2 <;>field_simp [pi_ne_zero] <;>ring
#print axioms unit_charge
end AdS5CFT4.Localization.DInstantonSource

