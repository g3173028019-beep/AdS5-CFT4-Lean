import AdS5CFT4.Localization.ClassicalRootMassAction
/-! # Actual noncompact determinant envelope for arbitrary finite B/C/D
The bound holds for every Cartan value including collision hyperplanes and
is controlled by the root Gaussian measure itself. Two local differentiations
of the full logarithm will use this common envelope. -/
open Real Set Finset MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.Localization.ClassicalRootMass
open MassLinear MassKernel MassEnvelope
def C (N k:ℕ)(s:ℝ):ℝ:=1+3*moment 2*((N:ℝ)+2*((roots N k).card:ℝ)*(2*|s|+1))
def E {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N):ℝ:=C N k s*(size x+1)
def dom {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N):ℝ:=2*exp (3*E k s x)
theorem C_pos (N k:ℕ)(s:ℝ):0<C N k s:=by
  unfold C;have :=moment_nn 2;positivity
theorem E_pos {N:ℕ}(k:ℕ)(s:ℝ)(x:cartan N):0<E k s x:=by
  unfold E;have :=ClassicalRootMass.C_pos N k s;have :=size_nonneg x;positivity
theorem bound2 {N:ℕ}(k:ℕ)(K:k≤2)(s:ℝ)(x:cartan N){m:ℝ}(hm:m∈Icc (-1:ℝ) 1):
  |L2 k s x m|≤E k s x:=by
  have M:=moment_nn 2
  have P:=size_nonneg x
  have a:|m|≤1:=abs_le.mpr hm
  let b:ℝ:=(2*|s|+1)*(size x+1)
  have B(r:Root N):|s*rootVal k x r+m|≤b∧|s*rootVal k x r-m|≤b:=by
    have H:=mul_le_mul_of_nonneg_left (root_size k K r x) (abs_nonneg s)
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul];unfold b;nlinarith [abs_nonneg s]
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul];unfold b;nlinarith [abs_nonneg s]
  have H(r:Root N):kernel (s*rootVal k x r+m)+kernel (s*rootVal k x r-m)≤2*(3*b*moment 2):=by
    have U:kernel (s*rootVal k x r+m)≤3*b*moment 2:=
      (bounds _).2.2.trans (by gcongr;exact (B r).1)
    have V:kernel (s*rootVal k x r-m)≤3*b*moment 2:=
      (bounds _).2.2.trans (by gcongr;exact (B r).2)
    linarith only [U,V]
  have S:=sum_le_sum (s:=roots N k) (fun r _↦H r)
  simp only [sum_const,nsmul_eq_mul] at S
  have h0:kernel m≤3*(size x+1)*moment 2:=(bounds _).2.2.trans (by gcongr;linarith)
  have h1:=mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α:=ℝ) N)
  have nn:0≤L2 k s x m:=by
    unfold L2
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (bounds _).1)
      (sum_nonneg (fun r _↦add_nonneg (bounds _).1 (bounds _).1))
  rw [abs_of_nonneg nn]
  unfold L2 E C
  unfold b at S
  linarith only [h1,S,show 0≤size x+1 by positivity]
private theorem mean {f g : ℝ→ℝ} {e : ℝ} (he : 0≤e) (D : ∀ z,HasDerivAt f (g z) z)
    (H : ∀ z ∈ Icc (-1:ℝ) 1, |g z|≤e) (Z : f 0=0) {m : ℝ} (hm : m∈Icc (-1:ℝ) 1) : |f m|≤e := by
  have Q := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦(D z).hasDerivWithinAt) (fun z hz ↦by simpa only [norm_eq_abs] using H z hz)
    (show (0:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num) hm
  rw [Z,sub_zero,sub_zero,norm_eq_abs,norm_eq_abs] at Q
  exact Q.trans (by simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hm) he)
theorem bound1 {N:ℕ}(k:ℕ)(K:k≤2)(s:ℝ)(x:cartan N){m:ℝ}(hm:m∈Icc (-1:ℝ) 1):
    |L1 k s x m|≤E k s x:=
  mean (ClassicalRootMass.E_pos k s x).le (second k s x) (fun _ hz↦bound2 k K s x hz) (L1_zero k s x) hm
theorem bound0 {N:ℕ}(k:ℕ)(K:k≤2)(s:ℝ)(x:cartan N){m:ℝ}(hm:m∈Icc (-1:ℝ) 1):
    |L k s x m|≤E k s x:=
  mean (ClassicalRootMass.E_pos k s x).le (first k s x) (fun _ hz↦bound1 k K s x hz) (L_zero k s x) hm
theorem integrable_dom (N k:ℕ)(s:ℝ):
    Integrable (dom (N:=N) k s) (rootMeasure N (parity k)):=by
  refine ((size_exp_root N (parity k) (parity_le k) (3*C N k s)).const_mul
    (2*exp (3*C N k s))).congr (Eventually.of_forall (fun x↦?_))
  unfold dom E
  rw [show 3*(C N k s*(size x+1))=3*C N k s+3*C N k s*size x by ring,Real.exp_add]
  ring
#print axioms integrable_dom
end AdS5CFT4.Localization.ClassicalRootMass
