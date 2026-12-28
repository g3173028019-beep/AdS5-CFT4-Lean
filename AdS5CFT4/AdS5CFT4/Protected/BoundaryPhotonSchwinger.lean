import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual Euclidean bulk transverse Maxwell profile via the
Schwinger integral: Φ(qz)=qz K₁(qz)=I₀(a), a=q²z²/4,
I_m(a)=∫₀∞ s^(−m) exp(−s−a/s) ds. No Bessel recurrence or
source normalization assumed; the moments' true differentiability
uses a compact-away-from-zero parameter bound from the exponential
power-series inequality. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real MeasureTheory Set Filter
open scoped Topology
abbrev ray:Measure ℝ:=volume.restrict (Ioi 0)
def density(m:ℕ)(a s:ℝ):ℝ:=exp (-s-a/s)/s^m
def moment(m:ℕ)(a:ℝ):ℝ:=∫s,density m a s ∂ray
def major(m:ℕ)(b:ℝ):ℝ:=(m.factorial:ℝ)/b^m
lemma density_nonneg(m:ℕ)(a:ℝ){s:ℝ}(hs:0<s):0≤density m a s:=by unfold density;positivity
lemma density_meas(m:ℕ)(a:ℝ):Measurable (density m a):=by unfold density;fun_prop
lemma inv_exp_bound(m:ℕ){b s:ℝ}(hb:0<b)(hs:0<s):
    (s^m)⁻¹*exp (-b/s)≤major m b:=by
  have N:0<(m.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos m
  have A:=Real.pow_div_factorial_le_exp (b/s) (div_nonneg hb.le hs.le) m
  have B:=mul_le_mul_of_nonneg_right A (exp_pos (-(b/s))).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at B
  have C:(b/s)^m*exp (-(b/s))≤(m.factorial:ℝ):=by
    have E:(b/s)^m/(m.factorial:ℝ)*exp (-(b/s))=((b/s)^m*exp (-(b/s)))/(m.factorial:ℝ):=by ring
    rw [E] at B
    simpa using (div_le_iff₀ N).mp B
  rw [div_pow,div_eq_mul_inv] at C
  unfold major
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  convert C using 1 <;> ring
lemma density_bound(m:ℕ){a b s:ℝ}(hb:0<b)(hab:b≤a)(hs:0<s):
    ‖density m a s‖≤major m b*exp (-s):=by
  rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg m a hs),density,sub_eq_add_neg,Real.exp_add]
  have H:exp (-a/s)≤exp (-b/s):=Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hab) hs.le)
  calc _=(s^m)⁻¹*exp (-a/s)*exp (-s):=by ring
       _≤((s^m)⁻¹*exp (-b/s))*exp (-s):=by gcongr
       _≤_:=mul_le_mul_of_nonneg_right (inv_exp_bound m hb hs) (exp_pos _).le

theorem actual_moment_L1(m:ℕ){a:ℝ}(ha:0<a):Integrable (density m a) ray:=by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (major m a)).mono'
  · exact (density_meas m a).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs using density_bound m ha le_rfl hs
lemma density_prime(m:ℕ)(a:ℝ){s:ℝ}(hs:0<s):
    HasDerivAt (fun x=>density m x s) (-density (m+1) a s) a:=by
  have J:HasDerivAt (fun x:ℝ=> -s-x/s) (-1/s) a:=by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id a).div_const s).const_sub (-s)
  unfold density
  convert J.exp.div_const (s^m) using 1
  rw [pow_succ];field_simp [hs.ne'] <;> ring

theorem actual_moment_prime(m:ℕ){a:ℝ}(ha:0<a):HasDerivAt (moment m) (-moment (m+1) a) a:=by
  have E:(-moment (m+1) a)=∫s, -density (m+1) a s ∂ray:=by rw [moment,integral_neg]
  rw [E]
  change HasDerivAt (fun x=>∫s,density m x s ∂ray) (∫s, -density (m+1) a s ∂ray) a
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x s=>density m x s) (F':=fun x s=> -density (m+1) x s)
    (s:=Ioi (a/2)) (bound:=fun s=>major (m+1) (a/2)*exp (-s)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun x=>(density_meas m x).aestronglyMeasurable)
    (actual_moment_L1 m ha) ((density_meas (m+1) a).neg.aestronglyMeasurable) ?_
    ((integrableOn_exp_neg_Ioi 0).const_mul _) ?_).2
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    intro x hx;rw [norm_neg];exact density_bound (m+1) (half_pos ha) hx.le hs
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    intro x hx;exact density_prime m x hs
#print axioms actual_moment_L1
#print axioms actual_moment_prime
end AdS5CFT4.Protected.BoundaryPhoton
