import AdS5CFT4.Localization.WilsonChiralBessel
import AdS5CFT4.Localization.ChiralExcitedGram
/-! # Bessel transition for every fixed excitation J at a moving Fermi edge
For actual orbitals n=N−J+r, the binomial numerator has N+r colours,
whereas the 't Hooft source still scales with N. A uniform exponential
majorant controls the entire moving polynomial, not only its first terms. -/
open Real Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ChiralEdgeLimit
open ChiralExcitedGram WilsonChiralBessel

def summand (J r N k : ℕ) (u : ℝ) := ((N+r).choose (k+J):ℝ)*(1/(N:ℝ))^(k+J)*u^k/k.factorial
def edgeI (J : ℕ) (u : ℝ) := (√u)^J*thick J u

theorem offset (r : ℕ) : Tendsto (fun N : ℕ ↦(↑(N+r):ℝ)/N) atTop (𝓝 1) := by
  have H := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (r:ℝ)).const_add 1
  simp only [mul_zero,add_zero] at H
  apply H.congr';filter_upwards [eventually_ge_atTop 1] with N hN
  have n : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  push_cast;field_simp

theorem single_limit (J r k : ℕ) (u : ℝ) : Tendsto (fun N ↦summand J r N k u) atTop
    (𝓝 (u^k/((k.factorial:ℝ)*(k+J).factorial))) := by
  have T := ((offset r).pow (k+J)).mul ((coeff_limit J k u).comp (tendsto_add_atTop_nat r))
  simp only [one_pow,one_mul] at T
  apply T.congr';filter_upwards [eventually_ge_atTop 1] with N hN
  have n : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have rN : (↑(N+r):ℝ)≠0 := by exact_mod_cast (show N+r≠0 by omega)
  have D : ((↑(N+r):ℝ)/N)*(1/(↑(N+r):ℝ))=1/N := by field_simp
  simp only [Function.comp_apply,term,summand]
  rw [←D,mul_pow];ring

theorem all (J r : ℕ) {u : ℝ} (hu : 0≤u) :
    Tendsto (fun N ↦∑'k,summand J r N k u) atTop (𝓝 (thick J u)) := by
  let A := 1+(r:ℝ)
  have ha : 0<A := by dsimp [A];positivity
  apply tendsto_tsum_of_dominated_convergence ((Real.summable_pow_div_factorial (A*u)).mul_left (A^J)) (single_limit J r · u)
  filter_upwards [eventually_ge_atTop 1] with N hN k
  have n : (1:ℝ)≤N := by exact_mod_cast hN
  have pn : (0:ℝ)<N := by linarith
  have R : (↑(N+r):ℝ)/N≤A := by
    apply (div_le_iff₀ pn).mpr
    dsimp [A];push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr n)]
  have C : ((N+r).choose (k+J):ℝ)*(1/(N:ℝ))^(k+J)≤A^(k+J) := by
    calc
      _≤(↑(N+r):ℝ)^(k+J)*(1/(N:ℝ))^(k+J) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow (N+r) (k+J)) (by positivity)
      _=((↑(N+r):ℝ)/N)^(k+J) := by rw [←mul_pow];ring
      _≤_ := pow_le_pow_left₀ (by positivity) R _
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold summand;positivity),summand]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right C (pow_nonneg hu k)) (by positivity)).trans_eq
  rw [pow_add,mul_pow];ring

theorem finite (J r n : ℕ) {u : ℝ} (hu : 0≤u) :
    transfer (n+r) J (√(u/(n+J:ℕ)))/(√(↑(n+J):ℝ))^J=
      exp ((u/(n+J:ℕ))/2)*(√u)^J*∑' k,summand J r (n+J) k u := by
  rw [tsum_eq_sum (s:=range (n+r+1)) (fun k hk ↦by
    have d := not_lt.mp (mt mem_range.mpr hk)
    simp [summand,Nat.choose_eq_zero_of_lt (show (n+J)+r<k+J by omega)])]
  rw [exact_gram,sq_sqrt (by positivity),assoc]
  have D : (√(u/(n+J:ℕ)))^J/(√(↑(n+J):ℝ))^J=(√u)^J/(↑(n+J):ℝ)^J := by
    rw [Real.sqrt_div hu,div_pow,div_div,←mul_pow,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [show ∀ a c:ℝ, exp ((u/(n+J:ℕ))/2)*(√(u/(n+J:ℕ)))^J*a/c=
      exp ((u/(n+J:ℕ))/2)*((√(u/(n+J:ℕ)))^J/c)*a by intros;ring,D,
    Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl;intro k _
  unfold summand
  rw [show n+r+J=n+J+r by omega,pow_add,div_pow,one_div,inv_pow,inv_pow]
  ring

theorem measured_edge (J r : ℕ) {u : ℝ} (hu : 0≤u) :
    Tendsto (fun n : ℕ ↦transfer (n+r) J (√(u/(n+J:ℕ)))/(√(↑(n+J):ℝ))^J) atTop (𝓝 (edgeI J u)) := by
  have T := (all J r hu).comp (tendsto_add_atTop_nat J)
  have e : Tendsto (fun N : ℕ ↦exp ((u/N)/2)) atTop (𝓝 1) := by
    have h:=(((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul u).div_const 2).rexp
    simpa only [mul_zero,zero_div,exp_zero,mul_one_div] using h
  have C := ((e.comp (tendsto_add_atTop_nat J)).mul_const ((√u)^J)).mul T
  simpa only [Function.comp_apply,one_mul,edgeI,finite J r _ hu] using C

#print axioms measured_edge
end AdS5CFT4.Localization.ChiralEdgeLimit
