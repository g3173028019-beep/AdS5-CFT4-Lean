import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! # Fixed-rank coefficient versus real fugacity saddle
A product of positive Bernoulli factors has ordered adjacent coefficient
ratios. The induction proves the full two-by-two Toeplitz inequality;
no assumption of a canonical large-deviation principle or CLT. -/
open Real Finset Polynomial
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.CanonicalCoefficients

def c : (n : ℕ) → (Fin n → ℝ) → ℤ → ℝ
  | 0,_,k => if k=0 then 1 else 0
  | n+1,a,k => c n (fun i ↦ a i.succ) k+a 0*c n (fun i ↦ a i.succ) (k-1)

def poly (n : ℕ) (a : Fin n → ℝ) : ℝ[X] := ∏ i, (1+C (a i)*X)

theorem nonneg : ∀ n (a : Fin n → ℝ), (∀ i,0≤a i) → ∀ k,0≤c n a k
  | 0,_,_,k => by simp [c];split <;> norm_num
  | n+1,a,ha,k => add_nonneg (nonneg n _ (fun i ↦ ha i.succ) _) (mul_nonneg (ha 0) (nonneg n _ (fun i ↦ ha i.succ) _))

theorem outside : ∀ n (a : Fin n → ℝ) k, k<0 ∨ (n:ℤ)<k → c n a k=0
  | 0,_,k,h => by simp [c,show k≠0 by omega]
  | n+1,a,k,h => by
    rw [c,outside n _ k (by omega),outside n _ (k-1) (by omega)]
    simp

theorem interior_pos : ∀ n (a : Fin n → ℝ), (∀ i,0<a i) → ∀ k,0≤k → k≤(n:ℤ) → 0<c n a k
  | 0,_,_,k,l,h => by
    have e : k=0 := by omega
    simp [c,e]
  | n+1,a,ha,k,l,h => by
    rw [c]
    by_cases le : k≤(n:ℤ)
    · exact add_pos_of_pos_of_nonneg (interior_pos n _ (fun i ↦ ha i.succ) k l le)
        (mul_nonneg (ha 0).le (nonneg n _ (fun i ↦ (ha i.succ).le) _))
    · exact add_pos_of_nonneg_of_pos (nonneg n _ (fun i ↦ (ha i.succ).le) _) (mul_pos (ha 0)
        (interior_pos n _ (fun i ↦ ha i.succ) (k-1) (by omega) (by omega)))

theorem toeplitz : ∀ n (w : Fin n → ℝ), (∀ i,0≤w i) → ∀ a b : ℤ,a≤b →
    c n w (a-1)*c n w (b+1) ≤ c n w a*c n w b
  | 0,w,hw,a,b,ab => by
    have h : a-1≠0 ∨ b+1≠0 := by omega
    rcases h with h|h <;> simp [c,h] <;> split_ifs <;> norm_num
  | n+1,w,hw,a,b,ab => by
    let v := fun i : Fin n ↦ w i.succ
    have ihh := toeplitz n v (fun i ↦ hw i.succ)
    have diag := ihh a b ab
    have diag' := ihh (a-1) (b-1) (by omega)
    have mid := ihh (a-1) b (by omega)
    have e : c n v (a-1)*c n v b ≤ c n v a*c n v (b-1) := by
      rcases ab.eq_or_lt with rfl|lt
      · exact le_of_eq (mul_comm ..)
      · simpa only [sub_add_cancel] using ihh a (b-1) (by omega)
    have e' := mid.trans e
    simp only [sub_add_cancel] at *
    change (c n v (a-1)+w 0*c n v (a-1-1))*(c n v (b+1)+w 0*c n v (b+1-1)) ≤ _
    simp only [add_sub_cancel_right,c]
    change _≤(c n v a+w 0*c n v (a-1))*(c n v b+w 0*c n v (b-1))
    nlinarith only [diag,mul_le_mul_of_nonneg_left diag' (sq_nonneg (w 0)),mul_le_mul_of_nonneg_left e' (hw 0)]

theorem c_coeff : ∀ n (w : Fin n → ℝ) (k : ℕ),c n w k=(poly n w).coeff k
  | 0,_,k => by simp [c,poly,coeff_one]
  | n+1,w,k => by
    let v := fun i : Fin n ↦ w i.succ
    have H : poly (n+1) w=(1+C (w 0)*X)*poly n v := Fin.prod_univ_succ _
    rw [H,c,add_mul,one_mul,coeff_add,mul_assoc,coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero]
      change c n v 0+w 0*c n v (-1)=_
      rw [outside n _ (-1) (by omega : (-1:ℤ)<0 ∨ _)]
      simpa using c_coeff n v 0
    | succ k =>
      rw [coeff_X_mul,c_coeff n _ (k+1)]
      have E : (((k+1:ℕ):ℤ)-1)=(k:ℤ) := by omega
      rw [E,c_coeff n _ k]

theorem eval_sum (n : ℕ) (w : Fin n → ℝ) (y : ℝ) :
    (∏ i : Fin n,(1+y*w i)) = ∑ k∈range (n+1), c n w k*y^k := by
  have e : (poly n w).natDegree≤n := by
    unfold poly
    apply (natDegree_prod_le (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ 1+C (w i)*X)).trans
    calc
      _ ≤ ∑ _i : Fin n,1 := by
        apply sum_le_sum;intro i _
        apply (natDegree_add_le ..).trans
        apply max_le (by simp)
        exact (natDegree_mul_le ..).trans (by simp)
      _ = _ := by simp
  have h := Polynomial.eval_eq_sum_range' (p:=poly n w) (n:=n+1) (by omega) y
  calc
    _ = (poly n w).eval y := by
      simp only [poly,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_X]
      apply prod_congr rfl;intro i _;ring
    _ = _ := by simpa only [c_coeff] using h

#print axioms toeplitz
end AdS5CFT4.Localization.CanonicalCoefficients
