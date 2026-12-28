import AdS5CFT4.Localization.MassLinear
import AdS5CFT4.Localization.MassAction
/-! # Common integrable bounds for the actual massive determinant and its derivatives
The unbounded eigenvalues are not truncated. A linear growth bound for the
log-curvature, integrated twice on a fixed mass interval, controls exp(L). -/
open Real Set Finset MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.Localization.MassEnvelope
open MassKernel MassAction MassLinear

def C (N : ℕ) (s : ℝ) := 1+3*moment 2*(1+(N:ℝ)^2*(2*|s|+1))
def E {N} (s : ℝ) (x : cartan N) := C N s*(size x+1)
def dom {N} (s : ℝ) (x : cartan N) := 2*exp (3*E s x)

theorem moment_nn (s : ℕ) : 0≤moment s := tsum_nonneg (fun j ↦ by have := p_pos j;positivity)
theorem C_pos (N : ℕ) (s : ℝ) : 0<C N s := by unfold C;have := moment_nn 2;positivity
theorem E_pos {N} (s : ℝ) (x : cartan N) : 0<E s x := by unfold E;have := C_pos N s;have := size_nonneg x;positivity

theorem bound2 {N} (s : ℝ) (x : cartan N) {m : ℝ} (hm : m∈Icc (-1:ℝ) 1) :
    |L2 s x m| ≤ E s x := by
  have M := moment_nn 2
  have P := size_nonneg x
  have mar : |m|≤1 := abs_le.mpr hm
  have B (i j : Fin N) : |gap s x i j+m|≤(2*|s|+1)*(size x+1) := by
    refine (abs_add_le _ _).trans ?_
    rw [gap,abs_mul]
    have G := (abs_sub (x i) (x j)).trans (add_le_add (coord_le x i) (coord_le x j))
    have H := mul_le_mul_of_nonneg_left G (abs_nonneg s)
    nlinarith [abs_nonneg s]
  have K (i j : Fin N) : kernel (gap s x i j+m)≤3*((2*|s|+1)*(size x+1))*moment 2 :=
    (bounds _).2.2.trans (by gcongr;exact B i j)
  have H := sum_le_sum (s:=univ) (fun i _ ↦sum_le_sum (s:=univ) (fun j _ ↦K i j))
  have h0 := (bounds m).2.2.trans (show 3*|m| * moment 2≤3*(size x+1)*moment 2 by gcongr;linarith)
  have nn : 0≤∑ i,∑ j,kernel (gap s x i j+m) := sum_nonneg (fun i _ ↦sum_nonneg (fun j _ ↦(bounds _).1))
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg (bounds _).1,abs_of_nonneg nn]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  unfold E C
  linarith only [h0,H,show 0≤size x+1 by positivity]

private theorem mean {f g : ℝ→ℝ} {e : ℝ} (he : 0≤e) (D : ∀ z,HasDerivAt f (g z) z)
    (H : ∀ z ∈ Icc (-1:ℝ) 1, |g z|≤e) (Z : f 0=0) {m : ℝ} (hm : m∈Icc (-1:ℝ) 1) : |f m|≤e := by
  have Q := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦(D z).hasDerivWithinAt) (fun z hz ↦by simpa only [norm_eq_abs] using H z hz)
    (show (0:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num) hm
  rw [Z,sub_zero,sub_zero,norm_eq_abs,norm_eq_abs] at Q
  exact Q.trans (by simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hm) he)

theorem bound1 {N} (s : ℝ) (x : cartan N) {m : ℝ} (hm : m∈Icc (-1:ℝ) 1) : |L1 s x m|≤E s x :=
  mean (E_pos s x).le (second s x) (fun _ hz ↦bound2 s x hz) (L1_zero s x) hm
theorem bound0 {N} (s : ℝ) (x : cartan N) {m : ℝ} (hm : m∈Icc (-1:ℝ) 1) : |L s x m|≤E s x :=
  mean (E_pos s x).le (first s x) (fun _ hz ↦bound1 s x hz) (L_zero s x) hm

theorem integrable_dom (N : ℕ) (s : ℝ) : Integrable (dom (N:=N) s) (weylMeasure N) := by
  refine ((size_exp N (3*C N s)).const_mul (2*exp (3*C N s))).congr (Eventually.of_forall (fun x ↦?_))
  unfold dom E
  rw [show 3*(C N s*(size x+1))=3*C N s+3*C N s*size x by ring,Real.exp_add];ring
#print axioms integrable_dom
end AdS5CFT4.Localization.MassEnvelope
