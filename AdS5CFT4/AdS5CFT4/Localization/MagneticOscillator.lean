import AdS5CFT4.Localization.MagneticHermite
/-! # Phase covariance of the actual two-orbital Gaussian integral
A displacement of opposite phase in the two pole factors produces a
fixed phase depending only on the occupied oscillator degrees. -/
open Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.MagneticOscillator
open WilsonMultiplicative MagneticHermite
def pair (n m : ℕ) (a b : ℂ) (x : ℝ) := shift n a x*shift m b x
def gram (n m : ℕ) (a b : ℂ) := ∫x,pair n m a b x ∂stdGaussian
def term (n m k l : ℕ) (a b : ℂ) (x : ℝ) := (amp n k a*amp m l b)*((hfun (n-k) x:ℂ)*(hfun (m-l) x:ℂ))
def mag (n m k l : ℕ) (a b : ℂ) : ℂ := if n-k=m-l then (amp n k a*amp m l b)*((n-k).factorial:ℂ) else 0

theorem separate (n m : ℕ) (a b : ℂ) (x : ℝ) :
    pair n m a b x=∑k∈range (n+1),∑l∈range (m+1),term n m k l a b x := by
  unfold pair;rw [expansion,expansion,sum_mul];apply sum_congr rfl;intro k hk
  rw [mul_sum];apply sum_congr rfl;intro l hl;unfold term;ring

theorem term_i (n m k l : ℕ) (a b : ℂ) : Integrable (term n m k l a b) stdGaussian :=
  (orth_i (n-k) (m-l)).const_mul _
theorem pair_i (n m : ℕ) (a b : ℂ) : Integrable (pair n m a b) stdGaussian := by
  simp_rw [funext (separate n m a b)]
  exact integrable_finsetSum _ (fun _ _ ↦integrable_finsetSum _ (fun _ _ ↦term_i ..))

theorem term_measure (n m k l : ℕ) (a b : ℂ) : (∫x,term n m k l a b x ∂stdGaussian)=mag n m k l a b := by
  unfold term mag;rw [integral_const_mul,orth];split <;> simp_all

theorem measure (n m : ℕ) (a b : ℂ) : gram n m a b=∑k∈range (n+1),∑l∈range (m+1),mag n m k l a b := by
  unfold gram;simp_rw [separate]
  rw [integral_finsetSum _ (fun k _ ↦integrable_finsetSum _ (fun l _ ↦term_i n m k l a b))]
  simp_rw [integral_finsetSum _ (fun l _ ↦term_i n m _ l a b),term_measure]

theorem phase {s t : ℂ} (st : s*t=1) (n m : ℕ) (a b : ℂ) :
    gram n m (s*a) (t*b)=s^n*t^m*gram n m a b := by
  rw [measure,measure,mul_sum];apply sum_congr rfl;intro k hk
  rw [mul_sum];apply sum_congr rfl;intro l hl
  have K := mem_range_succ_iff.mp hk;have L := mem_range_succ_iff.mp hl
  unfold mag;split
  · rename_i E
    have D : s^n*t^m=s^k*t^l := by
      calc
        _=s^(k+(n-k))*t^(l+(m-l)) := by rw [Nat.add_sub_of_le K,Nat.add_sub_of_le L]
        _=(s^k*t^l)*(s*t)^(n-k) := by rw [pow_add,pow_add,mul_pow,←E];ring
        _=_ := by simp [st]
    unfold amp;rw [D,mul_pow,mul_pow];ring
  · simp

#print axioms phase
end AdS5CFT4.Localization.MagneticOscillator
