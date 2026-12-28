import AdS5CFT4.Moduli.LLMFermionCell
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! A finite-N filled Bargmann sea does NOT have a sharp disk. Its
coherent-state diagonal is a truncated Poisson series; here it
converges exponentially to the LLM black/white occupation on both
sides of the rescaled edge. The edge itself is not estimated by this
large-deviation argument. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Finset Filter
open scoped Topology BigOperators
def weight(x:ℝ)(n:ℕ):ℝ:=exp (-x)*x^n/n.factorial
def seaProfile(N:ℕ)(x:ℝ):ℝ:=∑n∈range N,weight x n
def edgeRate(a:ℝ):ℝ:=a*exp (1-a)
theorem weights_sum {x:ℝ}(hx:0≤x):HasSum (weight x) 1:=ProbabilityTheory.hasSum_one_poissonMeasure ⟨x,hx⟩
theorem weights_nonneg {x:ℝ}(hx:0≤x)(n:ℕ):0≤weight x n:=by unfold weight;positivity
theorem bounded_sea(N:ℕ){x:ℝ}(hx:0≤x):0≤seaProfile N x ∧ seaProfile N x≤1:=by
  unfold seaProfile;constructor
  · exact sum_nonneg (fun n _↦weights_nonneg hx n)
  · rw [←(weights_sum hx).tsum_eq];exact (weights_sum hx).summable.sum_le_tsum _ (fun n _↦weights_nonneg hx n)
theorem change_rate(a:ℝ)(N n:ℕ):
    weight (a*N) n=exp ((N:ℝ)*(1-a))*a^n*weight N n :=by
  unfold weight;rw [mul_pow]
  rw [show -(a*N)=(N:ℝ)*(1-a)+(-N) by ring,exp_add];ring
theorem rate_pow(a:ℝ)(N:ℕ):edgeRate a^N=exp ((N:ℝ)*(1-a))*a^N:=by
  rw [edgeRate,mul_pow,exp_natCast_mul];ring
theorem rate_small {a:ℝ}(ha:0<a)(off:a≠1):0<edgeRate a ∧ edgeRate a<1:=by
  have lo:=Real.log_lt_sub_one_of_pos ha off
  unfold edgeRate;refine ⟨by positivity,?_⟩
  rw [←Real.exp_log ha,←Real.exp_add]
  apply Real.exp_lt_one_iff.mpr
  rw [Real.exp_log ha];linarith
/-- Outside the classical disk the finite-N black filling is small. -/
theorem exterior_edge {a:ℝ}(ha:1≤a)(N:ℕ):seaProfile N (a*N)≤edgeRate a^N :=by
  have positive:0≤a:=by linarith
  rw [seaProfile]
  calc
    _≤∑n∈range N,edgeRate a^N*weight N n:=by
      apply sum_le_sum;intro n hn;rw [change_rate,rate_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (le_of_lt (mem_range.mp hn))) (exp_pos _).le) (weights_nonneg (Nat.cast_nonneg N) n)
    _=edgeRate a^N*seaProfile N N:=by rw [seaProfile,mul_sum]
    _≤edgeRate a^N*1:=by exact mul_le_mul_of_nonneg_left (bounded_sea N (Nat.cast_nonneg N)).2 (by unfold edgeRate;positivity)
    _=_:=mul_one _
/-- Inside, it is the missing occupations that are exponentially small. -/
theorem interior_edge {a:ℝ}(ha:0≤a)(a1:a≤1)(N:ℕ):1-seaProfile N (a*N)≤edgeRate a^N:=by
  have hA:=weights_sum (mul_nonneg ha (Nat.cast_nonneg N))
  have hN:=weights_sum (Nat.cast_nonneg N:0≤(N:ℝ))
  have tail{v:ℝ}(hv:0≤v):seaProfile N v+∑'n:ℕ,weight v (n+N)=1:=
    ((weights_sum hv).summable.sum_add_tsum_nat_add N).trans (weights_sum hv).tsum_eq
  rw [show 1-seaProfile N (a*N)=∑'n:ℕ,weight (a*N) (n+N) by linarith only [tail (mul_nonneg ha (Nat.cast_nonneg N))]]
  have sA:Summable (fun n:ℕ↦weight (a*N) (n+N)):=(summable_nat_add_iff N).mpr hA.summable
  have sN:Summable (fun n:ℕ↦weight N (n+N)):=(summable_nat_add_iff N).mpr hN.summable
  have rn:0≤edgeRate a^N:=by unfold edgeRate;positivity
  calc
    _≤∑'n:ℕ,edgeRate a^N*weight N (n+N):=by
      apply sA.tsum_le_tsum _ (sN.mul_left _);intro n
      rw [change_rate,rate_pow];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha a1 (Nat.le_add_left _ _)) (exp_pos _).le) (weights_nonneg (Nat.cast_nonneg N) _)
    _=edgeRate a^N*(∑'n:ℕ,weight N (n+N)):=tsum_mul_left
    _≤edgeRate a^N*1:=by
      apply mul_le_mul_of_nonneg_left _ rn
      linarith only [tail (Nat.cast_nonneg N:0≤(N:ℝ)),(bounded_sea N (Nat.cast_nonneg N:0≤(N:ℝ))).1]
    _=_:=mul_one _
theorem sharp_disk_limit {a:ℝ}(ha:0<a)(off:a≠1):
    Tendsto (fun N:ℕ↦seaProfile N (a*N)) atTop (𝓝 (if a<1 then 1 else 0)):=by
  obtain ⟨h,h'⟩:=rate_small ha off
  have lim:=tendsto_pow_atTop_nhds_zero_of_lt_one h.le h'
  split_ifs with lo
  · have d:Tendsto (fun N:ℕ↦1-seaProfile N (a*N)) atTop (𝓝 0):=by
      apply squeeze_zero (fun N↦sub_nonneg.mpr ((bounded_sea N (by positivity)).2)) (interior_edge ha.le lo.le) lim
    convert d.const_sub 1 using 1 <;>simp
  · exact squeeze_zero (fun n↦(bounded_sea n (by positivity)).1) (exterior_edge (le_of_not_gt lo)) lim
#print axioms interior_edge
#print axioms exterior_edge
#print axioms sharp_disk_limit
end AdS5CFT4.Moduli.LLM
