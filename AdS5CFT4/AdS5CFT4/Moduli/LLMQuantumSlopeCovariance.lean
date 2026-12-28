import AdS5CFT4.Moduli.LLMBargmannSea
import AdS5CFT4.Moduli.LLMPeriodicPoissonMoments
/-! A universal radial derivative bound for every finite half-BPS
diagonal occupation projector, not only the vacuum disk or regular
rings. The true coherent-state weights are the Poisson distribution;
their variance is already derived from the actual factorial weights.
A nonnegative centered square gives the stronger q(1−q) bound. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Slope
open Real Filter Finset
open scoped Topology BigOperators

def profile(S:Finset ℕ)(t:ℝ):ℝ:=∑n∈S,weight t n
def indicator(S:Finset ℕ)(n:ℕ):ℝ:=if n∈S then 1 else 0
def cov(S:Finset ℕ)(t:ℝ):ℝ:=∑n∈S,((n:ℝ)-t)*weight t n

theorem actual_profile(S:Finset ℕ)(z:ℂ):
    coherentFill S z=profile S (‖z‖^2):=coherent_trace _ _

theorem profile_range(S:Finset ℕ){t:ℝ}(tp:0≤t):0≤profile S t ∧ profile S t≤1:=by
  unfold profile
  constructor
  · exact sum_nonneg (fun n _=>weights_nonneg tp n)
  · rw [←(weights_sum tp).tsum_eq]
    exact (weights_sum tp).summable.sum_le_tsum _ (fun n _=>weights_nonneg tp n)

theorem finite_indicator_sum(S:Finset ℕ)(f:ℕ→ℝ):
    HasSum (fun n=>indicator S n*f n) (∑n∈S,f n):=by
  have E:HasSum (fun n=>indicator S n*f n) (∑n∈S,indicator S n*f n):=
    hasSum_sum_of_ne_finset_zero (fun n hn=>by simp [indicator,hn])
  convert E using 1
  exact (Finset.sum_congr rfl (fun n hn=>by simp [indicator,hn])).symm

theorem centered_mean {t:ℝ}(tp:0≤t):
    HasSum (fun n:ℕ=>((n:ℝ)-t)*weight t n) 0:=by
  have E:HasSum (fun n:ℕ=>((n:ℝ)-t)*weight t n) (t-t*1):=by
    convert ((Periodic.poisson_first tp).sub ((weights_sum tp).mul_left t)) using 1
    funext n;ring
  simpa using E

theorem indicator_variance(S:Finset ℕ){t:ℝ}(tp:0≤t):
    HasSum (fun n=>(indicator S n-profile S t)^2*weight t n)
      (profile S t*(1-profile S t)):=by
  let q:=profile S t
  have h:HasSum (fun n=>(indicator S n-q)^2*weight t n) ((1-2*q)*q+q^2*1):=by
    convert (((finite_indicator_sum S (weight t)).mul_left (1-2*q)).add
      ((weights_sum tp).mul_left (q^2))) using 1
    · funext n
      by_cases e:n∈S <;>simp [indicator,e] <;>ring
    · rfl
  convert h using 1
  ring

theorem cross_moment(S:Finset ℕ){t:ℝ}(tp:0≤t):
    HasSum (fun n=>(indicator S n-profile S t)*((n:ℝ)-t)*weight t n) (cov S t):=by
  have h:= (finite_indicator_sum S (fun n=>((n:ℝ)-t)*weight t n)).sub
    ((centered_mean tp).mul_left (profile S t))
  convert h using 1
  · funext n;ring
  · unfold cov;ring

theorem weighted_square(S:Finset ℕ){t:ℝ}(tp:0≤t)(c:ℝ):
    HasSum (fun n=>((indicator S n-profile S t)-c*((n:ℝ)-t))^2*weight t n)
      (profile S t*(1-profile S t)-2*c*cov S t+c^2*t):=by
  convert (((indicator_variance S tp).sub ((cross_moment S tp).mul_left (2*c))).add
    ((Periodic.poisson_variance tp).mul_left (c^2))) using 1
  funext n;ring

theorem covariance_sq(S:Finset ℕ){t:ℝ}(tp:0<t):
    (cov S t)^2≤t*profile S t*(1-profile S t):=by
  let c:=cov S t/t
  have h:=weighted_square S tp.le c
  have pos:0≤profile S t*(1-profile S t)-2*c*cov S t+c^2*t:=by
    rw [←h.tsum_eq]
    exact tsum_nonneg (fun n=>mul_nonneg (sq_nonneg _) (weights_nonneg tp.le n))
  have E: t*(profile S t*(1-profile S t)-2*c*cov S t+c^2*t)=
    t*profile S t*(1-profile S t)-(cov S t)^2:=by
    dsimp [c]
    field_simp [tp.ne'] <;>ring
  have q:=mul_nonneg tp.le pos
  rw [E] at q
  linarith

#print axioms actual_profile
#print axioms covariance_sq
end AdS5CFT4.Moduli.LLM.Slope
