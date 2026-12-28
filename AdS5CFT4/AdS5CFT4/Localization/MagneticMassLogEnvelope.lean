import AdS5CFT4.Localization.MagneticMassLogAction
import AdS5CFT4.Localization.ChiralRadialStein
/-! # Actual uniform small-mass exponential domination
The full real minuscule determinant is allowed to grow at large Cartan
eigenvalues. A uniform LINEAR-in-Cartan log-curvature bound controls
both derivatives and the determinant on |m|≤1. Its product with the
actual polynomial magnetic Weyl weight has an integrable Gaussian
exponential envelope. -/
open Real Finset Set Filter MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.MagneticMassMeasure
open MassLinear HalfShiftBarnes MagneticMassRoot

def rootC:ℝ:=96*MassKernel.moment 2+π^2
def envelopeC {N:ℕ}(a:Fin N):ℝ:=1+((degree a:ℝ)+diagCount N)*rootC
def logEnv{N:ℕ}(a:Fin N)(x:cartan N):ℝ:=envelopeC a*(size x+1)

theorem rootC_nn:0≤rootC:=by unfold rootC;have M:=moment_two_nonneg;positivity
theorem diag_nn(N:ℕ):0≤diagCount N:=by unfold diagCount;positivity
theorem logEnv_pos{N:ℕ}(a:Fin N)(x:cartan N):0<logEnv a x:=by
  unfold logEnv envelopeC
  have M:=rootC_nn
  have D:=diag_nn N
  have S:=size_nonneg x
  positivity

theorem scaled_gap_bound{N:ℕ}(x:cartan N)(i j:Fin N){s:ℝ}(H:|s|≤1):
    |s*gap x i j|≤2*size x:=by
  have A:|gap x i j|≤|x i|+|x j|:=abs_sub _ _
  rw [abs_mul]
  calc
    _≤1*|gap x i j|:=mul_le_mul_of_nonneg_right H (abs_nonneg _)
    _≤_:=by linarith [A,coord_le x i,coord_le x j]

theorem root_log_bound{N:ℕ}(x:cartan N)(i j:Fin N)(c:Bool){s m:ℝ}
    (H:|s|≤1)(M:|m|≤1):|lcPair c (s*gap x i j) m|≤rootC*(size x+1):=by
  apply (lc_bound c _ _).trans
  have A:=scaled_gap_bound x i j H
  have P:=moment_two_nonneg
  have S:=size_nonneg x
  unfold rootC
  nlinarith only [mul_nonneg P (sub_nonneg.mpr A),mul_nonneg P (sub_nonneg.mpr M),P,
    mul_nonneg (sq_nonneg π) S]

theorem L2_bound{N:ℕ}(a:Fin N){s:ℝ}(H:|s|≤1)(x:cartan N){m:ℝ}(M:|m|≤1):
    |L2 a s x m|≤logEnv a x:=by
  have P:=moment_two_nonneg
  have S:=size_nonneg x
  have Q:0≤diagCount N:=diag_nn N
  have R:|curvature 0 0 m|≤rootC*(size x+1):=by
    apply (curvature_bound (d:=0) (by norm_num) 0 m).trans
    unfold rootC
    simp only [abs_zero,zero_add]
    nlinarith only [P,mul_nonneg P (sub_nonneg.mpr M),mul_nonneg P S,
      sq_nonneg π,mul_nonneg (sq_nonneg π) S]
  have U:|∑p∈neutral a,lcPair false (s*gap x p.1 p.2) m|≤((neutral a).card:ℝ)*(rootC*(size x+1)):=by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (s:=neutral a) (fun p _↦root_log_bound x p.1 p.2 false H M)).trans_eq (by simp)
  have V:|∑i∈others a,lcPair true (s*gap x i a) m|≤((others a).card:ℝ)*(rootC*(size x+1)):=by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (s:=others a) (fun i _↦root_log_bound x i a true H M)).trans_eq (by simp)
  have R':|diagCount N*curvature 0 0 m|≤diagCount N*(rootC*(size x+1)):=by
    rw [abs_mul,abs_of_nonneg Q]
    exact mul_le_mul_of_nonneg_left R Q
  unfold L2
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add R' U)) V).trans ?_)
  unfold logEnv envelopeC degree;push_cast
  nlinarith only [S]

private theorem mean_bound{f g:ℝ→ℝ}{e:ℝ}(E:0≤e)(D:∀m,HasDerivAt f (g m) m)
    (B:∀m∈Icc (-1:ℝ) 1,|g m|≤e)(Z:f 0=0){m:ℝ}(M:|m|≤1):|f m|≤e:=by
  have H:=(convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _↦(D z).hasDerivWithinAt) (fun z hz↦by simpa only [Real.norm_eq_abs] using B z hz)
    (show (0:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num) (abs_le.mp M)
  rw [Z,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at H
  exact H.trans (by simpa using mul_le_mul_of_nonneg_left M E)

theorem L1_bound{N:ℕ}(a:Fin N){s:ℝ}(H:|s|≤1)(x:cartan N){m:ℝ}(M:|m|≤1):
    |L1 a s x m|≤logEnv a x:=mean_bound (logEnv_pos a x).le (L_second a s x)
    (fun z hz↦L2_bound a H x (abs_le.mpr hz)) (L1_zero a s x) M

theorem L_bound{N:ℕ}(a:Fin N){s:ℝ}(H:|s|≤1)(x:cartan N){m:ℝ}(M:|m|≤1):
    |L a s x m|≤logEnv a x:=mean_bound (logEnv_pos a x).le (L_first a s x)
    (fun z hz↦L1_bound a H x (abs_le.mpr hz)) (L_zero a s x) M

theorem base_exp_linear{N:ℕ}(h:cartan N):
    Integrable (fun x↦exp (lin h x)) (gaussianCartan N):=by
  refine (ChiralRadialStein.integrable_term (fun _ :Fin N↦0) h).congr (Eventually.of_forall (fun x↦?_))
  simp [ChiralRadialStein.term,lin,exp_sum]

theorem base_size_exp(N:ℕ)(D:ℝ):Integrable (fun x:cartan N↦exp (D*size x)) (gaussianCartan N):=by
  let h (b:Fin N→Bool)(i:Fin N) := if b i then D else -D
  have H:=integrable_finsetSum univ (fun b _↦base_exp_linear (h b))
  apply H.mono' (Continuous.aestronglyMeasurable (by unfold size;fun_prop))
  filter_upwards with x
  let choose:=fun (i:Fin N)↦decide (0≤x i)
  have E(i:Fin N):D*|x i|=h choose i*x i:=by
    by_cases hi:0≤x i
    · simp [h,choose,hi,abs_of_nonneg hi]
    · simp [h,choose,hi,abs_of_neg (lt_of_not_ge hi)]
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),size,mul_sum]
  simp_rw [E]
  exact single_le_sum (f:=fun b↦exp (lin (h b) x)) (fun _ _↦(exp_pos _).le) (mem_univ choose)

theorem radius_size{N:ℕ}(x:cartan N):radius x≤(N+1:ℝ)*(size x+1)^2:=by
  have S:=size_nonneg x
  have H:∀i:Fin N,(x i)^2≤size x^2:=fun i↦by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (coord_le x i) 2
  have M:∑i,(x i)^2≤(N:ℝ)*size x^2:= (sum_le_sum (s:=univ) (fun i _↦H i)).trans_eq (by simp)
  unfold radius
  nlinarith only [M,S,sq_nonneg (size x),mul_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) S,Nat.cast_nonneg (α:=ℝ) N]

theorem polynomial_exp_bound{N:ℕ}(a:Fin N)(x:cartan N):
    envelope a x≤(5*(N+1:ℝ))^degree a*exp ((2*(degree a:ℝ))*size x):=by
  have S:=size_nonneg x
  have K:size x+1≤exp (size x):=by linarith [Real.add_one_le_exp (size x)]
  have A:radius x≤(N+1:ℝ)*(exp (size x))^2:=
    (radius_size x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) K 2) (by positivity))
  unfold envelope
  apply (pow_le_pow_left₀ (by have P:=radius_one x;positivity) (mul_le_mul_of_nonneg_left A (by norm_num)) _).trans_eq
  rw [←mul_assoc,mul_pow,←pow_mul,←Real.exp_natCast_mul]
  congr 1;push_cast;ring

def dom {N:ℕ}(a:Fin N)(x:cartan N):ℝ:=
  2*exp (3*logEnv a x)*envelope a x

theorem dom_int{N:ℕ}(a:Fin N):Integrable (dom a) (gaussianCartan N):=by
  let C:=envelopeC a
  let K:=2*exp (3*C)*(5*(N+1:ℝ))^degree a
  have H:Integrable (fun x:cartan N↦K*exp ((3*C+2*(degree a:ℝ))*size x)) (gaussianCartan N):=
    (base_size_exp N _).const_mul K
  apply H.mono' (Continuous.aestronglyMeasurable (by unfold dom logEnv envelope radius size;fun_prop))
  filter_upwards with x
  have A:=polynomial_exp_bound a x
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold dom envelope;have P:=radius_one x;positivity)]
  unfold dom
  apply (mul_le_mul_of_nonneg_left A (by positivity)).trans_eq
  unfold K C logEnv
  rw [show 3*(envelopeC a*(size x+1))=3*envelopeC a+3*envelopeC a*size x by ring,
    exp_add,show (3*envelopeC a+2*(degree a:ℝ))*size x=3*envelopeC a*size x+2*(degree a:ℝ)*size x by ring,exp_add]
  ring

#print axioms L2_bound
#print axioms dom_int
end AdS5CFT4.Localization.MagneticMassMeasure
