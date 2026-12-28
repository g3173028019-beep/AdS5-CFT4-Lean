import AdS5CFT4.Localization.WilsonGenusPolynomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Actual convergent finite-rank genus decomposition
We connect the formal finite Laguerre ODE to the measured real Wilson
integral by the absolute Cauchy product. Positivity of genus-polynomial
coefficients gives an N-independent factorial bound and a uniform
remainder estimate at each prescribed genus. -/
open Real Set Filter Polynomial
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.WilsonGenus

theorem measured_tsum (N : ℕ) {u : ℝ} (hu : 0≤u) :
    wilson N (sqrt (u/N))=∑' n,raw N n*u^n := by
  let f := fun n : ℕ ↦ (step N*u)^n/(n.factorial:ℝ)
  let g := fun n : ℕ ↦ lagCoeff N n*u^n
  have hs : HasSum f (exp (step N*u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have sf : Summable fun n ↦ ‖f n‖ := hs.summable.norm
  have sg : Summable fun n ↦ ‖g n‖ := by
    apply summable_of_ne_finset_zero (s:=Finset.range N)
    intro n hn
    have h : N<n+1 := by simp only [Finset.mem_range,not_lt] at hn;omega
    simp [g,lagCoeff,Nat.choose_eq_zero_of_lt h]
  rw [wilson_scaled_tsum N u hu,show (u/N)/2=step N*u by unfold step;ring,←hs.tsum_eq]
  have he : planarRankTerm N = fun n x ↦ lagCoeff N n*x^n := by
    funext n x
    simp [planarRankTerm,lagCoeff,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  rw [he]
  change (∑' n,f n)*(∑' n,g n)=_
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sf sg]
  apply tsum_congr
  intro n
  simp only [raw,series,PowerSeries.coeff_mul,expo,lag,PowerSeries.coeff_mk,Finset.sum_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ h
  have hsum : i+j=n := Finset.mem_antidiagonal.mp h
  rw [←hsum,pow_add]
  simp [f,g,mul_pow];ring

def tailPoly (g : ℕ) (p : ℕ[X]) : ℕ[X] := (Polynomial.divX^[g]) p

theorem tail_succ (g : ℕ) (p : ℕ[X]) : tailPoly (g+1) p = (tailPoly g p).divX := by
  rw [tailPoly,Function.iterate_succ_apply'];rfl

theorem tail_coeff (p : ℕ[X]) : ∀ g n,(tailPoly g p).coeff n = p.coeff (n+g)
  | 0,n => by simp [tailPoly]
  | g+1,n => by rw [tail_succ,Polynomial.coeff_divX,tail_coeff p g];congr 1;omega

theorem tail_value_one (p : ℕ[X]) : ∀ g,value (tailPoly g p) 1≤value p 1
  | 0 => le_rfl
  | g+1 => by rw [tail_succ];exact (divX_mass _).trans (tail_value_one p g)

def genusTail (d u : ℝ) (g : ℕ) := ∑' n, value (tailPoly g (genus n)) d*u^n/denom n
def genusTerm (u : ℝ) (g : ℕ) := ∑' n, ((genus n).coeff g:ℝ)*u^n/denom n

theorem tail_point_bound {d u : ℝ} (hd : d∈Icc (0:ℝ) 1) (hu : 0≤u) (g n : ℕ) :
    0≤value (tailPoly g (genus n)) d*u^n/denom n ∧
    value (tailPoly g (genus n)) d*u^n/denom n ≤ (2*u)^n/(n.factorial:ℝ) := by
  have h := ((value_le_one (tailPoly g (genus n)) hd).trans (tail_value_one (genus n) g)).trans (mass_bound n)
  have f : (n.factorial:ℝ)≤(n+1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have pos := denom_pos n
  refine ⟨div_nonneg (mul_nonneg (value_nonneg _ hd.1) (pow_nonneg hu n)) pos.le,?_⟩
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg hu n)) pos.le).trans
  rw [denom, mul_pow]
  have eq : (2:ℝ)^n*n.factorial*u^n/((n.factorial:ℝ)*(n+1).factorial) =
      (2:ℝ)^n*u^n/((n+1).factorial:ℝ) := by field_simp
  rw [eq]
  exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (pow_nonneg hu _)) (by positivity) f

theorem tail_summable {d u : ℝ} (hd : d∈Icc (0:ℝ) 1) (hu : 0≤u) (g : ℕ) :
    Summable (fun n ↦ value (tailPoly g (genus n)) d*u^n/denom n) :=
  (Real.summable_pow_div_factorial (2*u)).of_nonneg_of_le
    (fun n ↦ (tail_point_bound hd hu g n).1) (fun n ↦ (tail_point_bound hd hu g n).2)

theorem value_zero (p : ℕ[X]) : value p 0=(p.coeff 0:ℝ) := by rw [divX_value];ring

theorem term_eq_zero_tail (u : ℝ) (g : ℕ) : genusTerm u g=genusTail 0 u g := by
  apply tsum_congr;intro n;rw [value_zero,tail_coeff,zero_add]

theorem term_summable (u : ℝ) (hu : 0≤u) (g : ℕ) :
    Summable (fun n ↦ ((genus n).coeff g:ℝ)*u^n/denom n) := by
  simpa only [value_zero,tail_coeff,zero_add] using tail_summable (show (0:ℝ)∈Icc 0 1 by norm_num) hu g

theorem tail_next {d u : ℝ} (hd : d∈Icc (0:ℝ) 1) (hu : 0≤u) (g : ℕ) :
    genusTail d u g = genusTerm u g + d*genusTail d u (g+1) := by
  unfold genusTail genusTerm
  rw [←tsum_mul_left,←Summable.tsum_add (term_summable u hu g) ((tail_summable hd hu (g+1)).mul_left d)]
  apply tsum_congr;intro n
  rw [divX_value (tailPoly g (genus n)) d,tail_coeff,zero_add,tail_succ]
  ring

theorem tail_bound {d u : ℝ} (hd : d∈Icc (0:ℝ) 1) (hu : 0≤u) (g : ℕ) :
    0≤genusTail d u g ∧ genusTail d u g ≤ exp (2*u) := by
  have he : HasSum (fun n : ℕ ↦ (2*u)^n/(n.factorial:ℝ)) (exp (2*u)) := by
    rw [Real.exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp _
  rw [←he.tsum_eq]
  exact ⟨tsum_nonneg (fun n ↦ (tail_point_bound hd hu g n).1),
    (tail_summable hd hu g).tsum_le_tsum (fun n ↦ (tail_point_bound hd hu g n).2) he.summable⟩

theorem measured_is_tail {N : ℕ} (hN : 0<N) {u : ℝ} (hu : 0≤u) :
    wilson N (sqrt (u/N)) = genusTail ((step N)^2) u 0 := by
  rw [measured_tsum N hu,genusTail]
  apply tsum_congr;intro n
  rw [raw_as_genus hN];simp only [tailPoly,Function.iterate_zero_apply];ring

theorem planar_genus (u : ℝ) : genusTerm u 0=besselRatio u := by
  unfold genusTerm besselRatio
  apply tsum_congr;intro n
  rw [genus_zero];simp [denom]

#print axioms measured_is_tail
#print axioms tail_next
end AdS5CFT4.Localization.WilsonGenus
