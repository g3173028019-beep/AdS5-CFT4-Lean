import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic

/-! # Real exact finite harmonic-sum evaluation by coefficient extraction.
The energy needs Σ_{k=1}^M (-1)^k binom(M,k) binom(M+k,k)/k.
A single degree-shifted binomial polynomial proves the alternating
convolution vanishes, then the difference in M telescopes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistThreeWilson
open Finset Polynomial
set_option linter.unusedSimpArgs false

theorem alternating_product_zero (m : ℕ) :
    (∑ k∈range (m+2),(-1:ℚ)^k*((m+1).choose k:ℚ)*((m+k).choose k:ℚ))=0 := by
  let A : Polynomial ℚ:=1+X
  have P:(∑ k∈range (m+2),C ((-1:ℚ)^k*((m+1).choose k:ℚ))*A^(m+k))=A^m*(-X)^(m+1) := by
    calc
      _ = A^m*(∑ k∈range (m+2),(-A)^k*1^(m+1-k)*((m+1).choose k:Polynomial ℚ)) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k _
        rw [show -A=(-1)*A by ring,mul_pow,pow_add,map_mul,map_pow,map_neg,map_one,map_natCast]
        simp;ring
      _ = A^m*((-A)+1)^(m+1) := by rw [←add_pow]
      _ = _ := by rw [show (-A)+1= -X by dsimp [A];ring]
  have P0 : (A^m*(-X)^(m+1)).coeff m=0 := by
    rw [show -(X:Polynomial ℚ)=(-1)*X by ring,mul_pow,←mul_assoc,Polynomial.coeff_mul_X_pow']
    simp
  have H:=congrArg (fun f:Polynomial ℚ=>f.coeff m) P
  rw [P0] at H
  change (∑ k∈range (m+2),C ((-1:ℚ)^k*((m+1).choose k:ℚ))*(1+X)^(m+k)).coeff m=0 at H
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_one_add_X_pow] at H
  have E (k:ℕ):(m+k).choose m=(m+k).choose k:=Nat.choose_symm_add
  simpa only [E] using H

def rationalSummand (M k : ℕ) : ℚ :=
  (-1:ℚ)^k*(M.choose k:ℚ)*((M+k).choose k:ℚ)/(k:ℚ)

def rationalSum (M : ℕ) := ∑ k∈range M,rationalSummand M (k+1)

theorem summand_difference (m k : ℕ) (hk : 0<k) (hm : k≤m+1) :
    rationalSummand (m+1) k-rationalSummand m k =
      2/((m:ℚ)+1)*(-1:ℚ)^k*((m+1).choose k:ℚ)*((m+k).choose k:ℚ) := by
  have a0 : (m.choose k:ℚ)*((m:ℚ)+1)=((m+1).choose k:ℚ)*((m+1-k:ℕ):ℚ) := by exact_mod_cast Nat.choose_mul_succ_eq m k
  rw [Nat.cast_sub hm,Nat.cast_add,Nat.cast_one] at a0
  have b0 : ((m+k).choose k:ℚ)*((m:ℚ)+k+1)=((m+k+1).choose k:ℚ)*((m:ℚ)+1) := by
    have H:=Nat.choose_mul_succ_eq (m+k) k
    rw [show m+k+1-k=m+1 by omega] at H
    exact_mod_cast H
  have nz:(k:ℚ)≠0:=by exact_mod_cast hk.ne'
  have nm:((m:ℚ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero m
  have H : ((m:ℚ)+1)*(((m+1).choose k:ℚ)*((m+k+1).choose k:ℚ)-
        (m.choose k:ℚ)*((m+k).choose k:ℚ)) =
        2*(k:ℚ)*((m+1).choose k:ℚ)*((m+k).choose k:ℚ) := by
    linear_combination (-((m+k).choose k:ℚ))*a0+(-((m+1).choose k:ℚ))*b0
  have E : ((m+1).choose k:ℚ)*((m+k+1).choose k:ℚ)-(m.choose k:ℚ)*((m+k).choose k:ℚ) =
        (2*(k:ℚ)*((m+1).choose k:ℚ)*((m+k).choose k:ℚ))/((m:ℚ)+1) :=
    (eq_div_iff nm).mpr (by simpa only [mul_comm] using H)
  calc
    _=(-1:ℚ)^k/(k:ℚ)*(((m+1).choose k:ℚ)*((m+k+1).choose k:ℚ)-
        (m.choose k:ℚ)*((m+k).choose k:ℚ)) := by
      unfold rationalSummand
      rw [show m+1+k=m+k+1 by omega]
      ring
    _=_ := by rw [E];field_simp [nz,nm] <;> ring

theorem sum_step (m:ℕ) : rationalSum (m+1)-rationalSum m = -2/((m:ℚ)+1) := by
  have ext : (∑ k∈range (m+1),rationalSummand m (k+1))=rationalSum m := by
    rw [sum_range_succ,rationalSum]
    simp [rationalSummand,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
  have alt:=alternating_product_zero m
  rw [sum_range_succ'] at alt
  simp at alt
  unfold rationalSum at *
  calc
    _=(∑ k∈range (m+1),(rationalSummand (m+1) (k+1)-rationalSummand m (k+1))) := by
      rw [sum_sub_distrib,ext]
    _=2/((m:ℚ)+1)*(∑ k∈range (m+1),(-1:ℚ)^(k+1)*((m+1).choose (k+1):ℚ)*((m+k+1).choose (k+1):ℚ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [summand_difference m (k+1) (by omega) (by have :=mem_range.mp hk;omega),Nat.add_assoc]
      ring
    _=_ := by
      have S:(∑ k∈range (m+1),(-1:ℚ)^(k+1)*((m+1).choose (k+1):ℚ)*((m+k+1).choose (k+1):ℚ))= -1 := by
        simpa only [Nat.add_assoc] using (show (∑ k∈range (m+1),(-1:ℚ)^(k+1)*((m+1).choose (k+1):ℚ)*((m+(k+1)).choose (k+1):ℚ))= -1 from by linarith [alt])
      rw [S];ring

theorem harmonic_identity (M : ℕ) : rationalSum M= -2*harmonic M := by
  induction M with
  | zero=>simp [rationalSum,harmonic]
  | succ M ih=>
      rw [harmonic_succ]
      have H:=sum_step M
      push_cast
      linear_combination H+ih

end AdS5CFT4.Perturbative.TwistThreeWilson
#print axioms AdS5CFT4.Perturbative.TwistThreeWilson.harmonic_identity
