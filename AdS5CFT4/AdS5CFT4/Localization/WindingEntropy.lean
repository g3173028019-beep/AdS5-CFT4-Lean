import AdS5CFT4.Localization.DirectBinomialEntropy
import AdS5CFT4.Localization.Planar
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Exponentially scaled Laguerre coefficients, with true factorials
The coefficient bounds are individual binomial terms and the exponential
series, before any limiting saddle is taken. The Poisson term's rate is
deduced from Mathlib Stirling with the endpoint conditions made explicit. -/
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.HighWinding
open CanonicalObservable

def poisson (m : ℕ) (x : ℝ) := x^m/(m.factorial:ℝ)

theorem binomial_cap {N j : ℕ} (hj : j≤N) {d : ℝ} (hd : 0≤d) :
    (N.choose j:ℝ)*d^j≤(1+d)^N := by
  rw [add_comm (1:ℝ),add_pow];simp only [one_pow,mul_one]
  simpa only [mul_comm (N.choose j:ℝ)] using (single_le_sum (f:=fun i ↦ d^i*(N.choose i:ℝ))
    (fun i _ ↦ by positivity) (mem_range.mpr (show j<N+1 by omega)))

theorem upper_tilt (N : ℕ) {a d : ℝ} (ha : 0≤a) (hd : 0<d) :
    associatedAtNeg N a ≤ ((1+d)^N/d)*exp (a/d) := by
  calc
    _ ≤ ∑ m∈Finset.range N, ((1+d)^N/d)*((a/d)^m/(m.factorial:ℝ)) := by
      apply sum_le_sum;intro m hm
      have h := binomial_cap (N:=N) (j:=m+1) (Finset.mem_range.mp hm) hd.le
      have scale : 0≤(a/d)^m/(d*(m.factorial:ℝ)) := by positivity
      have L := mul_le_mul_of_nonneg_right h scale
      rw [pow_succ,div_pow] at L
      simp only [div_pow]
      convert L using 1 <;> field_simp [(pow_pos hd m).ne'] <;> ring
    _= ((1+d)^N/d)*∑ m∈Finset.range N, (a/d)^m/(m.factorial:ℝ) := by rw [Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (div_nonneg ha hd.le) N) (by positivity)

theorem choose_rate {ν : ℝ} (hν : 0<ν) (hν' : ν<1) (j : ℕ → ℕ)
    (hj : ∀ N,j N≤N) (h : Tendsto (fun N ↦ filling N (j N)) atTop (𝓝 ν)) :
    Tendsto (fun N : ℕ ↦ log (N.choose (j N):ℝ)/N) atTop (𝓝 (binEntropy ν)) := by
  exact DirectBinomialEntropy.choose_rate hν hν' j hj h

theorem poisson_log {N j : ℕ} (hn : 0<N) (hj : 0<j) {a : ℝ} (ha : 0<a) :
    log (poisson j (N*a))/N = filling N j*(1+log (a/filling N j))-
      ((log (2*filling N j)+log N)/2+log (Stirling.stirlingSeq j))/N := by
  have n : (0:ℝ)<N := by exact_mod_cast hn
  have m : (0:ℝ)<j := by exact_mod_cast hj
  have f : 0<filling N j := div_pos m n
  have H := Stirling.log_stirlingSeq_formula j
  rw [log_div m.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num : (2:ℝ)≠0) m.ne'] at H
  rw [poisson,log_div (pow_pos (mul_pos n ha) _).ne' (by positivity),log_pow,log_mul n.ne' ha.ne',
    log_div ha.ne' f.ne',log_mul (by norm_num : (2:ℝ)≠0) f.ne']
  unfold filling
  rw [log_div m.ne' n.ne'];field_simp
  linear_combination 2*H

theorem poisson_rate {ν a : ℝ} (hν : 0<ν) (ha : 0<a) (j : ℕ → ℕ) (A : ℕ → ℝ)
    (hj : Tendsto j atTop atTop) (hf : Tendsto (fun N ↦ filling N (j N)) atTop (𝓝 ν))
    (hA : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun N : ℕ ↦ log (poisson (j N) (N*A N))/N) atTop (𝓝 (ν*(1+log (a/ν)))) := by
  have V := (hA.div hf hν.ne').log (div_pos ha hν).ne'
  have L := ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hj).log (sqrt_pos_of_pos pi_pos).ne')
  have J := (hf.const_mul 2).log (by positivity : 2*ν≠0)
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have C := ((J.div_const 2).add L).mul inv
  have T := (tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have Z : Tendsto (fun N : ℕ ↦ log (N:ℝ)/N) atTop (𝓝 0) := by simpa [Function.comp_def] using T
  have H := (hf.mul ((tendsto_const_nhds (x:=(1:ℝ))).add V)).sub (C.add (Z.div_const 2))
  simp only [mul_zero,zero_div,zero_add,sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1,hj.eventually_ge_atTop 1,hA.eventually (lt_mem_nhds ha)] with N hn hJ hA'
  rw [poisson_log hn hJ hA'];simp only [Pi.div_apply,Function.comp_apply];ring
#print axioms poisson_rate
end AdS5CFT4.Localization.HighWinding
