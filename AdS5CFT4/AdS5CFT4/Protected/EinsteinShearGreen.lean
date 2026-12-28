import AdS5CFT4.Protected.ContactFrame
import AdS5CFT4.Gauge.ShearAction
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Zero boundary momentum: actual inverse of the Einstein radial shear action
At fixed positive radius, G(z,r)=min(z⁴,r⁴)/4. Its distributional radial
equation is given in integral form for *any* L¹ source, without assuming
continuity, shell equations, a hidden UV subtraction, or a full graviton tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.EinsteinShear
open Real MeasureTheory Filter Set Contact
open scoped Topology

def green (z r:ℝ):=min (z^4/4) (r^4/4)
def field (J:ℝ→ℝ) (z:ℝ):=∫ r,green z r*J r ∂rayMeasure
def tail (J:ℝ→ℝ) (z:ℝ):=∫ r in Ioi z,J r
lemma green_nonneg (z r:ℝ):0≤green z r:=by unfold green;exact le_min (by positivity) (by positivity)
lemma green_pos {z r:ℝ} (hz:0<z) (hr:0<r):0<green z r:=by unfold green;exact lt_min (by positivity) (by positivity)
lemma green_upper (z r:ℝ):green z r≤z^4/4:=min_le_left _ _
lemma green_bound (z r:ℝ):green z r≤z^2*r^2/4:=by
  rcases le_total (z^2) (r^2) with h|h
  · exact (min_le_left _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z)])
  · exact (min_le_right _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg r)])
private lemma glip {R x y:ℝ} (hx:x∈Ioo 0 R) (hy:y∈Ioo 0 R) (r:ℝ):
    |green x r-green y r|≤R^3*|x-y|:=by
  have H:=abs_min_sub_min_le_max (x^4/4) (r^4/4) (y^4/4) (r^4/4)
  simp only [sub_self,abs_zero,max_eq_left (abs_nonneg (x^4/4-y^4/4))] at H
  apply H.trans
  have F:x^4/4-y^4/4=(x-y)*((x+y)*(x^2+y^2)/4):=by ring
  have hr:0<R:=hx.1.trans hx.2
  have B:(x+y)*(x^2+y^2)/4≤R^3:=by
    have S:x^2+y^2≤2*R^2:=by nlinarith only [pow_le_pow_left₀ hx.1.le hx.2.le 2,pow_le_pow_left₀ hy.1.le hy.2.le 2]
    have T:=mul_le_mul (show x+y≤2*R by linarith [hx.2,hy.2]) S (by positivity) (by positivity)
    nlinarith only [T]
  rw [F,abs_mul,abs_of_nonneg (by have X:=hx.1;have Y:=hy.1;positivity : 0≤(x+y)*(x^2+y^2)/4),mul_comm (|x-y|)]
  exact mul_le_mul_of_nonneg_right B (abs_nonneg _)

lemma fieldL1 {J:ℝ→ℝ} (h:Integrable J rayMeasure) (z:ℝ):Integrable (fun r=>green z r*J r) rayMeasure:=by
  apply (h.norm.const_mul (z^4/4)).mono'
    (((show Measurable (green z) by unfold green;fun_prop).aestronglyMeasurable).mul h.aestronglyMeasurable)
  filter_upwards with r
  change ‖green z r*J r‖≤_
  rw [norm_mul,Real.norm_of_nonneg (green_nonneg _ _)];exact mul_le_mul_of_nonneg_right (green_upper _ _) (norm_nonneg _)

theorem field_deriv {J:ℝ→ℝ} (h:Integrable J rayMeasure) {z:ℝ} (hz:0<z):
    HasDerivAt (field J) (z^3*tail J z) z:=by
  let R:=z+1
  let D:=fun r:ℝ=>if z<r then z^3*J r else 0
  have eq:(∫ r,D r ∂rayMeasure)=z^3*tail J z:=by
    have E:D= (Ioi z).indicator (fun r=>z^3*J r):=rfl
    rw [E,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hz.le),integral_const_mul,tail]
  rw [←eq];apply (hasDerivAt_integral_of_dominated_loc_of_lip (F:=fun x r=>green x r*J r) (F':=D)
    (bound:=fun r=>R^3*‖J r‖) (s:=Ioo 0 R) (Ioo_mem_nhds hz (by dsimp [R];linarith)) _ (fieldL1 h z) _ _ (h.norm.const_mul _) _).2
  · exact Eventually.of_forall fun x=>(fieldL1 h x).aestronglyMeasurable
  · exact ((h.aestronglyMeasurable.const_mul (z^3)).indicator measurableSet_Ioi)
  · filter_upwards with r
    rw [lipschitzOnWith_iff_dist_le_mul];intro x hx y hy
    have R0:0<R:=by dsimp [R];linarith
    rw [Real.dist_eq,Real.dist_eq,←sub_mul,abs_mul,Real.coe_nnabs,abs_of_nonneg (show 0≤R^3*‖J r‖ by positivity)]
    have L:=mul_le_mul_of_nonneg_right (glip hx hy r) (abs_nonneg (J r))
    simpa only [Real.norm_eq_abs,mul_right_comm] using L
  · filter_upwards [rayMeasure.ae_ne z,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r rn hr
    rcases lt_or_gt_of_ne rn with A|A
    · have Q:(fun x=>green x r*J r)=ᶠ[𝓝 z] fun _=>r^4/4*J r:=by
        filter_upwards [lt_mem_nhds A] with y hy
        unfold green;rw [min_eq_right (by nlinarith only [pow_le_pow_left₀ (le_of_lt hr) hy.le 4])]
      rw [show D r=0 by simp [D,not_lt_of_ge A.le]]
      exact (hasDerivAt_const z _).congr_of_eventuallyEq Q
    · have Q:(fun x=>green x r*J r)=ᶠ[𝓝 z] fun x=>x^4/4*J r:=by
        filter_upwards [Ioo_mem_nhds hz A] with y hy
        unfold green;rw [min_eq_left (by nlinarith only [pow_le_pow_left₀ hy.1.le hy.2.le 4])]
      have K:=(((hasDerivAt_pow 4 z).div_const 4).mul_const (J r)).congr_of_eventuallyEq Q
      convert K using 1 <;> simp [D,A] <;> ring

/-- The original Einstein-Hilbert canonical momentum, not an assigned scalar
operator. With the action prefactor removed, its loss across any two radii
equals the integral of the source. Suffices for the distributional equation. -/
theorem einstein_momentum {J:ℝ→ℝ} (h:Integrable J rayMeasure) {L G z:ℝ}
    (hL:0<L) (hG:0<G) (hz:0<z) (P:AdS5CFT4.Gauge.ShearGeometry.Jet)
    (hP:0<P.b) (hw:P.w= -1/z) (hv:P.v=1/z^2):
    AdS5CFT4.Gauge.ShearGeometry.canonical L G z P (deriv (field J) z)=L^3/(16*π*G)*tail J z:=by
  rw [AdS5CFT4.Gauge.ShearGeometry.canonical_eq hL hG hz P hP hw hv,(field_deriv h hz).deriv];field_simp [hz.ne']
theorem integrated_einstein {J:ℝ→ℝ} (h:Integrable J rayMeasure) {a b:ℝ} (ha:0<a) (hb:0<b):
    deriv (field J) a/a^3-deriv (field J) b/b^3=∫ u in a..b,J u:=by
  have hj : IntegrableOn J (Ioi 0) volume:=h
  have H:=intervalIntegral.integral_interval_add_Ioi (hj.mono_set (Ioi_subset_Ioi ha.le)) (hj.mono_set (Ioi_subset_Ioi hb.le))
  rw [(field_deriv h ha).deriv,(field_deriv h hb).deriv]
  unfold tail;field_simp [ha.ne',hb.ne'];linear_combination -H
end AdS5CFT4.Protected.Witten.EinsteinShear
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.einstein_momentum
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.integrated_einstein
