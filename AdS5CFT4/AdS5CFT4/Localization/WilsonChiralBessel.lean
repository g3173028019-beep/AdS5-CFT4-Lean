import AdS5CFT4.Localization.WilsonGenusStrong
/-! # All-orders planar susceptibility from the finite-rank Laguerre polynomial
Differentiate at finite N first. A convergent dominated rank limit for the
whole derivative series, at fixed coupling, avoids exchanging an uncontrolled
derivative with an asymptotic formula. -/
open Real Filter Finset Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonChiralBessel
open WilsonGenus

def term (m N k : ℕ) (u : ℝ) := (N.choose (k+m):ℝ)*(1/(N:ℝ))^(k+m)*u^k/k.factorial
def thick (m : ℕ) (u : ℝ) := ∑' k : ℕ,u^k/((k.factorial:ℝ)*(k+m).factorial)

theorem coeff_limit (m k : ℕ) (u : ℝ) : Tendsto (fun N ↦term m N k u) atTop
    (𝓝 (u^k/((k.factorial:ℝ)*(k+m).factorial))) := by
  have H : Tendsto (fun N : ℕ ↦(N:ℝ)*(1/N)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N h
    have n : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
    field_simp
  have T := (((ProbabilityTheory.tendsto_choose_mul_pow_atTop (k+m) H).mul_const (u^k)).div_const (k.factorial:ℝ))
  have E : 1^(k+m)/((k+m).factorial:ℝ)*u^k/k.factorial=u^k/((k.factorial:ℝ)*(k+m).factorial) := by simp;ring
  rw [E] at T
  exact T

theorem family_limit (m : ℕ) {u : ℝ} (hu : 0≤u) :
    Tendsto (fun N ↦∑'k,term m N k u) atTop (𝓝 (thick m u)) := by
  apply tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial u) (coeff_limit m · u)
  filter_upwards [eventually_ge_atTop 1] with N hN k
  have n : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  have C : (N.choose (k+m):ℝ)*(1/(N:ℝ))^(k+m)≤1 := by
    calc
      _≤(N:ℝ)^(k+m)*(1/(N:ℝ))^(k+m):=mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow N (k+m)) (by positivity)
      _=1 := by rw [←mul_pow];field_simp;simp
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold term;positivity),term]
  exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right C (pow_nonneg hu k)) (by positivity)

theorem finite_mass (N : ℕ) (u : ℝ) :
    associatedAtNeg N (u/N)/N=∑'k,term 1 N k u := by
  rw [tsum_eq_sum (s:=range N) (fun k hk ↦by
    have H := not_lt.mp (mt mem_range.mpr hk)
    simp [term,Nat.choose_eq_zero_of_lt (show N<k+1 by omega)])]
  rw [associatedAtNeg,Finset.sum_div];apply sum_congr rfl;intro k _
  unfold term;rw [pow_succ,div_pow];ring

theorem finite_slope (N : ℕ) (u : ℝ) :
    assocSlope N (u/N)/(N:ℝ)^2=∑'k,term 2 N k u := by
  cases N with
  | zero => simp [assocSlope,term]
  | succ n =>
    rw [tsum_eq_sum (s:=range n) (fun k hk ↦by
      have H := not_lt.mp (mt mem_range.mpr hk)
      simp [term,Nat.choose_eq_zero_of_lt (show n+1<k+2 by omega)])]
    rw [assocSlope,Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_sub,Nat.sub_zero,pow_zero,mul_one,zero_mul,mul_zero,zero_div,add_zero,Finset.sum_div]
    apply sum_congr rfl;intro k _
    unfold term
    rw [show k+1+1=k+2 by omega,Nat.factorial_succ k]
    simp only [Nat.add_sub_cancel,Nat.cast_succ,Nat.cast_mul]
    rw [pow_add,div_pow]
    simp only [one_div,←inv_pow]
    field_simp (disch := positivity)
    ring_nf
    have X : (1+(n:ℝ))⁻¹^k*(1+(n:ℝ))^k=1 := by
      rw [←mul_pow,inv_mul_cancel₀ (by positivity),one_pow]
    linear_combination (norm:=ring_nf) -(((1+n).choose (2+k):ℝ)*u^k)*X

theorem slopes {u : ℝ} (hu : 0≤u) :
    Tendsto (fun N : ℕ ↦assocSlope N (u/N)/(N:ℝ)^2) atTop (𝓝 (besselSlope u)) ∧
    Tendsto (fun N : ℕ ↦associatedAtNeg N (u/N)/N) atTop (𝓝 (besselRatio u)) := by
  constructor
  · simp only [finite_slope];exact family_limit 2 hu
  · simp only [finite_mass];exact family_limit 1 hu

#print axioms slopes
end AdS5CFT4.Localization.WilsonChiralBessel



