import AdS5CFT4.Perturbative.HarmonicAngular
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # Absolute harmonic-number moment sums for the actual singleton trace

Spradlin–Volovich hep-th/0408178v3 (5.11)–(5.13) uses the one-loop
eigenvalue h(j) in the j-th two-singleton irreducible module. The
harmonic eigenvalue is the same previously integrated harmonic action
normalization. Sum the three required weighted moments by genuine
Cauchy products (no formal differential manipulation of a series).
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Hagedorn
open Real Finset
open HarmonicCut (harmonic)
open scoped BigOperators

def a (x : ℝ) (i : ℕ) : ℝ := x^(i+1)/((i:ℝ)+1)
def b (x : ℝ) (i : ℕ) : ℝ := x^i
def aM (x : ℝ) (p i : ℕ) := ((i:ℝ)+1)^p*a x i
def bM (x : ℝ) (p i : ℕ) := (i:ℝ)^p*b x i
def conv (f g : ℕ→ℝ) (n : ℕ) := ∑ i∈range (n+1),f i*g (n-i)
def hp (x : ℝ) (p n : ℕ) := ((n:ℝ)+1)^p*harmonic (n+1)*x^(n+1)

private theorem cauchy {f g : ℕ→ℝ} {A B : ℝ} (hf : HasSum f A) (hg : HasSum g B)
    (pf : ∀ n,0≤f n) (pg : ∀ n,0≤g n) : HasSum (conv f g) (A*B) := by
  have f' : Summable (fun n=>‖f n‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pf _)] using hf.summable
  have g' : Summable (fun n=>‖g n‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pg _)] using hg.summable
  unfold conv
  rw [←hf.tsum_eq,←hg.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm f' g'

private theorem no_abs {x : ℝ} (hx : 0≤x) (h : x<1) : ‖x‖<1 := by
  rwa [Real.norm_eq_abs,abs_of_nonneg hx]

theorem a0_sum {x : ℝ} (hx : 0≤x) (h : x<1) :
    HasSum (aM x 0) (-Real.log (1-x)) := by
  convert Real.hasSum_pow_div_log_of_abs_lt_one (x:=x) (by rwa [abs_of_nonneg hx]) using 1
  funext n
  simp [aM,a]
theorem a1_sum {x : ℝ} (hx : 0≤x) (h : x<1) :
    HasSum (aM x 1) (x/(1-x)) := by
  have H := (hasSum_geometric_of_norm_lt_one (no_abs hx h)).mul_left x
  convert H using 1
  · funext i
    unfold aM a
    rw [pow_one,pow_succ]
    field_simp [show (i:ℝ)+1≠0 by positivity] <;> ring
  · ring
theorem a2_sum {x : ℝ} (hx : 0≤x) (h : x<1) :
    HasSum (aM x 2) (x/(1-x)^2) := by
  have H := (((hasSum_coe_mul_geometric_of_norm_lt_one (no_abs hx h)).add
    (hasSum_geometric_of_norm_lt_one (no_abs hx h))).mul_left x)
  convert H using 1
  · funext i
    unfold aM a
    rw [pow_succ]
    field_simp [show (i:ℝ)+1≠0 by positivity] <;> ring
  · field_simp [ne_of_lt h] <;> ring

theorem b0_sum {x : ℝ} (hx : 0≤x) (h : x<1) :
    HasSum (bM x 0) (1-x)⁻¹ := by
  convert hasSum_geometric_of_norm_lt_one (no_abs hx h) using 1
  funext n
  simp [bM,b]
theorem b1_sum {x : ℝ} (hx : 0≤x) (h : x<1) :
    HasSum (bM x 1) (x/(1-x)^2) := by
  convert hasSum_coe_mul_geometric_of_norm_lt_one (no_abs hx h) using 1
  funext n
  simp [bM,b]
theorem b2_sum {x : ℝ} (hx : 0≤x) (h : x<1) :
    HasSum (bM x 2) (x*(1+x)/(1-x)^3) := by
  exact hasSum_sq_mul_geometric_of_norm_lt_one (no_abs hx h)

private theorem conv00 (x : ℝ) (n : ℕ) :
    conv (aM x 0) (bM x 0) n=harmonic (n+1)*x^(n+1) := by
  unfold conv aM bM a b harmonic
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [pow_zero,one_mul]
  rw [div_mul_eq_mul_div,←pow_add,show i+1+(n-i)=n+1 by omega]
  ring

private theorem weighted1 (x : ℝ) (n : ℕ) :
    conv (aM x 1) (bM x 0) n+conv (aM x 0) (bM x 1) n=
      ((n:ℝ)+1)*conv (aM x 0) (bM x 0) n := by
  simp only [conv,←Finset.sum_add_distrib,Finset.mul_sum,aM,bM]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have H : (↑(n-i):ℝ)=(n:ℝ)-i := by rw [Nat.cast_sub (by omega)]
  rw [H]
  ring

private theorem weighted2 (x : ℝ) (n : ℕ) :
    conv (aM x 2) (bM x 0) n+2*conv (aM x 1) (bM x 1) n+
      conv (aM x 0) (bM x 2) n=
      ((n:ℝ)+1)^2*conv (aM x 0) (bM x 0) n := by
  simp only [conv,Finset.mul_sum,←Finset.sum_add_distrib,aM,bM]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have H : (↑(n-i):ℝ)=(n:ℝ)-i := by rw [Nat.cast_sub (by omega)]
  rw [H]
  ring

theorem harmonic_moments {x : ℝ} (hx : 0≤x) (h : x<1) :
    HasSum (hp x 0) (-Real.log (1-x)/(1-x)) ∧
    HasSum (hp x 1) (x*(1-Real.log (1-x))/(1-x)^2) ∧
    HasSum (hp x 2) (x*(1+2*x-(1+x)*Real.log (1-x))/(1-x)^3) := by
  have p (m i : ℕ) : 0≤aM x m i := by unfold aM a;positivity
  have q (m i : ℕ) : 0≤bM x m i := by unfold bM b;positivity
  have S00 := cauchy (a0_sum hx h) (b0_sum hx h) (p 0) (q 0)
  have S10 := cauchy (a1_sum hx h) (b0_sum hx h) (p 1) (q 0)
  have S01 := cauchy (a0_sum hx h) (b1_sum hx h) (p 0) (q 1)
  have S20 := cauchy (a2_sum hx h) (b0_sum hx h) (p 2) (q 0)
  have S11 := (cauchy (a1_sum hx h) (b1_sum hx h) (p 1) (q 1)).mul_left 2
  have S02 := cauchy (a0_sum hx h) (b2_sum hx h) (p 0) (q 2)
  have hn : 1-x≠0 := (sub_pos.mpr h).ne'
  refine ⟨?_,?_,?_⟩
  · convert S00 using 1
    · funext n
      rw [conv00]
      unfold hp
      ring
    · ring
  · convert S10.add S01 using 1
    · funext n
      simp only [Pi.add_apply,weighted1,conv00,hp]
      ring
    · field_simp [hn] <;> ring
  · convert (S20.add S11).add S02 using 1
    · funext n
      simp only [Pi.add_apply,weighted2,conv00,hp]
      ring
    · field_simp [hn] <;> ring

#print axioms harmonic_moments
end AdS5CFT4.Perturbative.Hagedorn
