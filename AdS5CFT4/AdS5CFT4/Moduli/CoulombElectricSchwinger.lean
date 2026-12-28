import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
/-! Analytic electric continuation of the unit-charge W Gaussian proper-time
integrand. The causal contour and historical 1/(16π²) magnetic determinant
normalization are physical inputs; no exact interacting vacuum decay. -/
noncomputable section
namespace AdS5CFT4.Moduli.ElectricSchwinger
open Real Filter Set
open scoped Topology

def electricSpin (u:ℝ):ℝ:=4*(cos u-1)^2
def complexHeat (z:ℂ):ℂ:=z/Complex.sinh z*(4*(Complex.cosh z-1)^2)
theorem actual_electric_continue (u:ℝ):
 complexHeat ((u:ℂ)*Complex.I)=((u/sin u*electricSpin u:ℝ):ℂ):=by
 unfold complexHeat electricSpin
 rw [Complex.sinh_mul_I,Complex.cosh_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
 rw [mul_div_mul_right _ _ Complex.I_ne_zero]
 push_cast <;>ring

def pole(E:ℝ)(n:ℕ):ℝ:=(n:ℝ)*π/E
def numerator(M E t:ℝ):ℝ:=E*exp (-(M^2)*t)*electricSpin (E*t)/t^2
def electricDensity(M E t:ℝ):ℝ:=numerator M E t/sin (E*t)
def poleCoeff(M E:ℝ)(n:ℕ):ℝ:=numerator M E (pole E n)/(E*(-1:ℝ)^n)
lemma pole_mul {E:ℝ}(ep:0<E)(n:ℕ): E*pole E n=(n:ℝ)*π:=by
 unfold pole
 field_simp [ep.ne']
lemma pole_pos {E:ℝ}(ep:0<E){n:ℕ}(hn:0<n):0<pole E n:=by
 unfold pole;positivity

theorem actual_pole_limit {E:ℝ}(ep:0<E)(M:ℝ){n:ℕ}(hn:0<n):
 Tendsto (fun t:ℝ=>(t-pole E n)*electricDensity M E t)
   (𝓝[≠] (pole E n)) (𝓝 (poleCoeff M E n)):=by
 have P:=pole_pos ep hn
 have Z:sin (E*pole E n)=0:=by rw [pole_mul ep,Real.sin_nat_mul_pi]
 have D:HasDerivAt (fun t:ℝ=>sin (E*t)) (E*(-1:ℝ)^n) (pole E n):=by
  have H:HasDerivAt (fun t:ℝ=>sin (E*t)) (cos (E*pole E n)*E) (pole E n):=by
   convert (Real.hasDerivAt_sin (E*pole E n)).comp (pole E n) ((hasDerivAt_id (pole E n)).const_mul E) using 1 <;> simp [Function.comp_def]
  rwa [pole_mul ep,Real.cos_nat_mul_pi,mul_comm] at H
 have N:ContinuousAt (numerator M E) (pole E n):=by
  unfold numerator electricSpin
  fun_prop (disch:=first | exact P.ne' | exact pow_ne_zero _ P.ne')
 have H:=N.continuousWithinAt.tendsto.div D.tendsto_slope
   (mul_ne_zero ep.ne' (pow_ne_zero _ (by norm_num)))
 unfold poleCoeff
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 have hn':t≠pole E n:=ht
 unfold electricDensity
 change numerator M E t / slope (fun t => sin (E*t)) (pole E n) t = _
 rw [slope_def_field,Z,sub_zero]
 by_cases Zt:sin (E*t)=0
 · simp [Zt]
 · field_simp [Zt,sub_ne_zero.mpr hn'] <;>ring

theorem even_pole {E:ℝ}(ep:0<E)(M:ℝ)(k:ℕ):poleCoeff M E (2*k)=0:=by
 unfold poleCoeff numerator electricSpin
 rw [pole_mul ep,Real.cos_nat_mul_pi,pow_mul (-1:ℝ)]
 norm_num

def prob(M E:ℝ):ℝ:=exp (-π*M^2/E)
def oddWeight(q:ℝ)(k:ℕ):ℝ:=(q^2)^k/((2*k+1:ℕ):ℝ)^2
lemma prob_range {M E:ℝ}(mp:0<M)(ep:0<E):0<prob M E ∧ prob M E<1:=by
 unfold prob
 have X:0<π*M^2/E:=by positivity
 exact ⟨exp_pos _,Real.exp_lt_one_iff.mpr (by convert neg_lt_zero.mpr X using 1 <;>ring)⟩
theorem odd_pole {E:ℝ}(ep:0<E)(M:ℝ)(k:ℕ):
 poleCoeff M E (2*k+1)=(-16*E^2/π^2*prob M E)*oddWeight (prob M E) k:=by
 have nk:((2*k+1:ℕ):ℝ)≠0:=by positivity
 have Q:exp (-(M^2)*pole E (2*k+1))=(prob M E)^(2*k+1):=by
  rw [prob,←Real.exp_nat_mul]
  congr 1
  unfold pole
  push_cast
  ring
 unfold poleCoeff numerator electricSpin
 rw [Q,pole_mul ep,Real.cos_nat_mul_pi,pow_add (-1:ℝ),pow_mul (-1:ℝ)]
 rw [pow_add (prob M E),pow_mul (prob M E)]
 unfold pole oddWeight
 norm_num
 field_simp [ep.ne',pi_ne_zero,nk] <;>ring

theorem odd_series_bounds {q:ℝ}(hq:0≤q)(q1:q<1):
 Summable (oddWeight q) ∧ 1≤∑' k:ℕ,oddWeight q k ∧
 (∑' k:ℕ,oddWeight q k)≤(1-q^2)⁻¹:=by
 have q2:q^2<1:=by nlinarith [mul_pos (sub_pos.mpr q1) (show 0<1+q by linarith)]
 have H:=summable_geometric_of_lt_one (sq_nonneg q) q2
 have non:∀k:ℕ,0≤oddWeight q k:=fun k=>by unfold oddWeight;positivity
 have le:∀k:ℕ,oddWeight q k≤(q^2)^k:=by
  intro k
  unfold oddWeight
  have K:1≤((2*k+1:ℕ):ℝ)^2:=by push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  exact div_le_self (by positivity) K
 have S:=Summable.of_nonneg_of_le non le H
 refine ⟨S,?_,?_⟩
 · simpa [oddWeight] using S.le_tsum 0 (fun k _=>non k)
 · rw [←tsum_geometric_of_lt_one (sq_nonneg q) q2]
   exact S.tsum_le_tsum le H
-- Supplied causal contour gives -π/(16π²) times raw residue sum for Im L.
def causalRate(M E:ℝ):ℝ:= -(∑' k:ℕ,poleCoeff M E (2*k+1))/(8*π)
theorem actual_odd_rate {E:ℝ}(ep:0<E)(M:ℝ):
 causalRate M E=2*E^2/π^3*prob M E*(∑' k:ℕ,oddWeight (prob M E) k):=by
 unfold causalRate
 simp_rw [odd_pole ep]
 rw [tsum_mul_left]
 field_simp [pi_ne_zero] <;>ring

theorem actual_positive_rate_bounds {M E:ℝ}(mp:0<M)(ep:0<E):
 0<causalRate M E ∧
 2*E^2/π^3*prob M E≤causalRate M E ∧
 causalRate M E≤(2*E^2/π^3*prob M E)/(1-prob M E^2):=by
 have Q:=prob_range mp ep
 have B:=odd_series_bounds Q.1.le Q.2
 have K:0<2*E^2/π^3*prob M E:=by exact mul_pos (by positivity) Q.1
 rw [actual_odd_rate ep]
 refine ⟨mul_pos K (lt_of_lt_of_le zero_lt_one B.2.1),?_,?_⟩
 · simpa using mul_le_mul_of_nonneg_left B.2.1 K.le
 · simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left B.2.2 K.le
-- Historical independently measured disk instanton is πM²/E−2πTL²+πEz².
theorem disk_exponent_ratio {M T L z E:ℝ}(ep:0<E):
 E*(π*M^2/E-2*π*T*L^2+π*E*z^2)=
 π*M^2-2*π*T*L^2*E+π*E^2*z^2:=by
 field_simp [ep.ne'] <;>ring
#print axioms actual_electric_continue
#print axioms actual_pole_limit
#print axioms even_pole
#print axioms odd_pole
#print axioms odd_series_bounds
#print axioms actual_positive_rate_bounds
#print axioms disk_exponent_ratio
end AdS5CFT4.Moduli.ElectricSchwinger
