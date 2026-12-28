import AdS5CFT4.Localization.EllipsoidRenormalizedModes
import AdS5CFT4.Localization.MassLinear
/-! # True finite-rank ellipsoid determinant domination and convergence
The explicit normalized rectangular-cutoff pair is bounded by z²
for every real gap, uniformly in cutoff, including collisions.
Consequently the complete finite-colour product converges to the
actual Weyl Vandermonde and is dominated by it *before* Gaussian
integration. No formal interchange of cutoff and matrix integral.
-/
open Real Set MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidWeylDominance
open EllipsoidModeCancellation EllipsoidRenormalizedModes MassLinear

theorem zero_pair(b:ℝ){M K:ℕ}(M0:0<M)(K0:0<K):renPair b 0 M K=0:=by
  unfold renPair detPair
  have H:(∏m∈range M,∏n∈range K,
    mode b 0 m n*mode b 0 (m+1) (n+1)/(mode b 0 (m+1) n*mode b 0 m (n+1)))=0:=by
    apply prod_eq_zero (mem_range.2 M0)
    apply prod_eq_zero (mem_range.2 K0)
    simp [mode,level]
  rw [H,mul_zero]

theorem bound {b:ℝ}(B:0<b)(z:ℝ){M K:ℕ}(M0:0<M)(K0:0<K):
    0≤renPair b z M K ∧ renPair b z M K≤z^2:=by
  by_cases Z:z=0
  · subst z;rw [zero_pair b M0 K0];norm_num
  rw [ren_eq B Z M0 K0]
  have A:0<(M:ℝ)*b:=mul_pos (by positivity) B
  have C:0<(K:ℝ)/b:=div_pos (by positivity) B
  have H:(M*b)^2≤(M*b+K/b)^2:=by nlinarith only [sq_nonneg ((K:ℝ)/b),mul_nonneg A.le C.le]
  have D:0<(1+z^2/((M:ℝ)*b)^2)*(1+z^2/(K/b)^2):=by positivity
  constructor
  · positivity
  · apply (div_le_iff₀ D).2
    have T:z^2/(M*b+K/b)^2≤z^2/(M*b)^2:=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos A) H
    have U:1+z^2/(M*b+K/b)^2≤(1+z^2/(M*b)^2)*(1+z^2/(K/b)^2):=by
      calc
        _≤1+z^2/(M*b)^2:=by linarith only [T]
        _≤_:=le_mul_of_one_le_right (by positivity) (by linarith [div_nonneg (sq_nonneg z) (sq_nonneg ((K:ℝ)/b))])
    exact mul_le_mul_of_nonneg_left U (sq_nonneg _)

theorem limit_all {b:ℝ}(B:0<b)(z:ℝ):
    Tendsto (fun n:ℕ ↦renPair b z (n+1) (n+1)) atTop (𝓝 (z^2)):=by
  by_cases Z:z=0
  · subst z
    simp only [zero_pair b (Nat.succ_pos _) (Nat.succ_pos _),zero_pow (by decide : 2≠0)]
    exact tendsto_const_nhds
  · exact root_limit B Z

def weight {N:ℕ}(b:ℝ)(n:ℕ)(x:cartan N):ℝ:=
  ∏i:Fin N,∏j∈Ioi i,renPair b (x j-x i) (n+1) (n+1)

theorem weight_nonneg {N:ℕ}{b:ℝ}(B:0<b)(n:ℕ)(x:cartan N):0≤weight b n x:=by
  unfold weight
  exact prod_nonneg (fun i _ ↦prod_nonneg (fun j _ ↦(bound B (x j-x i) (Nat.succ_pos _) (Nat.succ_pos _)).1))
theorem weight_bound {N:ℕ}{b:ℝ}(B:0<b)(n:ℕ)(x:cartan N):weight b n x≤weylWeight x:=by
  unfold weight
  rw [weylWeight_differences]
  simp only [←Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · exact fun i _ ↦prod_nonneg (fun j _ ↦(bound B (x j-x i) (Nat.succ_pos _) (Nat.succ_pos _)).1)
  · intro i _
    apply Finset.prod_le_prod₀
    · exact fun j _ ↦(bound B (x j-x i) (Nat.succ_pos _) (Nat.succ_pos _)).1
    · exact fun j _ ↦(bound B (x j-x i) (Nat.succ_pos _) (Nat.succ_pos _)).2

theorem weight_measurable {N:ℕ}(b:ℝ)(n:ℕ):Measurable (weight (N:=N) b n):=by
  unfold weight renPair detPair mode level
  fun_prop

theorem weight_limit {N:ℕ}{b:ℝ}(B:0<b)(x:cartan N):
    Tendsto (fun n:ℕ ↦weight b n x) atTop (𝓝 (weylWeight x)):=by
  rw [weylWeight_differences]
  simp only [←Finset.prod_pow]
  unfold weight
  apply tendsto_finsetProd _
  intro i _
  apply tendsto_finsetProd _
  intro j _
  exact limit_all B (x j-x i)

def sourceCutoff {N:ℕ}(b:ℝ)(n:ℕ)(h:cartan N):ℝ:=
  ∫x:cartan N,weight b n x*exp (lin h x) ∂gaussianCartan N

theorem integral_limit {N:ℕ}{b:ℝ}(B:0<b)(h:cartan N):
    Tendsto (fun n:ℕ ↦sourceCutoff b n h) atTop (𝓝 (sourceIntegral h)):=by
  have E(x:cartan N):sourceWeight h x=weylWeight x*exp (lin h x):=by
    unfold sourceWeight lin
    rw [←exp_sum]
  apply tendsto_integral_filter_of_dominated_convergence (μ:=gaussianCartan N) (l:=atTop)
    (F:=fun n:ℕ ↦fun x:cartan N ↦weight b n x*exp (lin h x))
    (f:=sourceWeight h) (sourceWeight h)
  · filter_upwards with n
    apply Measurable.aestronglyMeasurable
    exact (weight_measurable b n).mul (by unfold lin;fun_prop)
  · filter_upwards with n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_nonneg B n x) (exp_pos _).le),E]
    exact mul_le_mul_of_nonneg_right (weight_bound B n x) (exp_pos _).le
  · exact integrable_sourceWeight h
  · filter_upwards with x
    rw [E]
    exact (weight_limit B x).mul_const _

#print axioms weight_bound
#print axioms integral_limit
end AdS5CFT4.Localization.EllipsoidWeylDominance
