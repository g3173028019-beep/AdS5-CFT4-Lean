import AdS5CFT4.Localization.DInstantonSource
import AdS5CFT4.Localization.DInstantonBPS
/-! # The omitted source-point boundary term really vanishes in the H⁻¹ axion gauge
The physical inverse dilaton has a continuous zero extension at the
singular source. Test the *actual* measured linking flux, not a formal
statement that the source term should vanish by a choice of integration constant. -/
open Real Filter MeasureTheory Set Finset
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonActionCore
open DInstantonCoordinates DInstantonLaplacian DInstantonBPS DInstantonLink DInstantonSource
def recip (a:X) (g c:ℝ) (x:X):=q a x^4/(g*q a x^4+c*s a^2*s x^2)
theorem qzero (a x:X):q a x=0 ↔ x=a := by
  constructor
  · intro H;ext i
    have P:(x i-a i)^2≤q a x := by
      simp only [q,form,one_mul];exact Finset.single_le_sum (f:=fun j ↦(x j-a j)^2) (fun _ _ ↦sq_nonneg _) (mem_univ i)
    rw [H] at P;nlinarith [sq_nonneg (x i-a i)]
  · rintro rfl;simp [q,form]
theorem positive_den {a:X} {g c:ℝ} (A:0<s a) (G:0<g) (C:0<c) (x:X):
    0<g*q a x^4+c*s a^2*s x^2 := by
  by_cases e:q a x=0
  · have X:=(qzero a x).mp e;subst x;rw [(qzero a a).mpr rfl];positivity
  · exact add_pos_of_pos_of_nonneg (mul_pos G (by exact lt_of_le_of_ne (by positivity) (pow_ne_zero 4 e).symm)) (by positivity)
private theorem cont_q (a:X):Continuous (q a):=by unfold q form;fun_prop
private theorem cont_s:Continuous s:=by unfold s form;fun_prop
theorem continuous_recip {a:X} {g c:ℝ} (A:0<s a) (G:0<g) (C:0<c):Continuous (recip a g c) := by
  have Q₄:Continuous (fun x:X ↦q a x^4):=(cont_q a).pow 4
  have S₂:Continuous (fun x:X ↦s x^2):=cont_s.pow 2
  exact Q₄.div ((continuous_const.mul Q₄).add (continuous_const.mul S₂)) (fun x ↦(positive_den A G C x).ne')
theorem on_regular {a x:X} {g c:ℝ} (A:0<s a) (G:0<g) (C:0<c) (Q:q a x≠0):
    recip a g c x=(field a g c x)⁻¹ := by
  have D:=(positive_den A G C x).ne'
  have P:=(DInstantonBPS.positive (a:=a) (x:=x) G C.le).ne'
  unfold recip field green DInstantonFluxJet.f at *;field_simp [D,P,Q] <;>ring
theorem inner_zero {a:X} {g c:ℝ} (A:0<s a) (G:0<g) (C:0<c):
    Tendsto (fun r ↦∫n:Nine,-normal a r n/(field a g c (ray a r n)) ∂surface) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have V:recip a g c a=0:=by simp [recip,(qzero a a).mpr rfl]
  have H:=point_source A (recip a g c) (continuous_recip A G C)
  rw [V,mul_zero] at H;apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  unfold tested;apply integral_congr_ae;filter_upwards with n
  rw [on_regular A G C (by rw [radius];exact pow_ne_zero 2 (ne_of_gt hr)),div_eq_mul_inv]
#print axioms inner_zero
end AdS5CFT4.Localization.DInstantonActionCore

