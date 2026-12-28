import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Actual log-coordinate longitudinal constraint for the
double-logarithmic Sudakov ladder (arXiv:2201.04616 Eq.3.3).
For x_i=-log α_i, z_i=log s+log β_i the positive variables
have the same order and x_i<z_i. In ascending coordinates, peel
the largest members of both lists. The positive unit-Jacobian
log chart of dα/α,dβ/β and the leading double-log ordered region
are the specified ladder approximation, not a derivation of
non-ladder Feynman graph suppression. The two-bound integral
is evaluated directly, rather than assuming a Catalan count. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleLog
open Real Set
open scoped Interval

def vol : ℕ→ℝ→ℝ→ℝ
  | 0,_,_=>1
  | n+1,A,B=>∫ z in (0:ℝ)..B,∫ x in (0:ℝ)..min A z, vol n x z

def w (n : ℕ) (A B : ℝ) :=
  A^(n+1)*B^(n+1)/((n+1).factorial:ℝ)^2-
    A^(n+2)*B^n/(((n+2).factorial:ℝ)*(n.factorial:ℝ))

def inner (n : ℕ) (A B : ℝ) :=
  A^(n+2)*B^(n+1)/(((n+2).factorial:ℝ)*((n+1).factorial:ℝ))-
    A^(n+3)*B^n/(((n+3).factorial:ℝ)*(n.factorial:ℝ))

theorem inner_integral (n : ℕ) (A B : ℝ) :
    (∫ x in (0:ℝ)..A,w n x B)=inner n A B := by
  have F:Continuous (fun x=>x^(n+1)*B^(n+1)/((n+1).factorial:ℝ)^2):=by fun_prop
  have G:Continuous (fun x=>x^(n+2)*B^n/(((n+2).factorial:ℝ)*(n.factorial:ℝ))):=by fun_prop
  unfold w inner
  rw [intervalIntegral.integral_sub (F.intervalIntegrable _ _) (G.intervalIntegrable _ _)]
  simp_rw [show ∀ x:ℝ,x^(n+1)*B^(n+1)/((n+1).factorial:ℝ)^2=
    (B^(n+1)/((n+1).factorial:ℝ)^2)*x^(n+1) by intros;ring,
    show ∀ x:ℝ,x^(n+2)*B^n/(((n+2).factorial:ℝ)*(n.factorial:ℝ))=
    (B^n/(((n+2).factorial:ℝ)*(n.factorial:ℝ)))*x^(n+2) by intros;ring,
    intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (by omega : n+1+1≠0),zero_pow (by omega : n+2+1≠0),sub_zero]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp <;>ring

theorem upper_integral (n : ℕ) (A B L : ℝ) :
    (∫ z in L..B,inner n A z)=w (n+1) A B-w (n+1) A L := by
  have F:Continuous (fun z=>A^(n+2)*z^(n+1)/(((n+2).factorial:ℝ)*((n+1).factorial:ℝ))):=by fun_prop
  have G:Continuous (fun z=>A^(n+3)*z^n/(((n+3).factorial:ℝ)*(n.factorial:ℝ))):=by fun_prop
  unfold inner w
  rw [intervalIntegral.integral_sub (F.intervalIntegrable _ _) (G.intervalIntegrable _ _)]
  simp_rw [show ∀ z:ℝ,A^(n+2)*z^(n+1)/(((n+2).factorial:ℝ)*((n+1).factorial:ℝ))=
    (A^(n+2)/(((n+2).factorial:ℝ)*((n+1).factorial:ℝ)))*z^(n+1) by intros;ring,
    show ∀ z:ℝ,A^(n+3)*z^n/(((n+3).factorial:ℝ)*(n.factorial:ℝ))=
    (A^(n+3)/(((n+3).factorial:ℝ)*(n.factorial:ℝ)))*z^n by intros;ring,
    intervalIntegral.integral_const_mul,integral_pow]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp <;>ring

theorem diagonal_integral (n : ℕ) (A : ℝ) :
    (∫ z in (0:ℝ)..A,inner n z z)=w (n+1) A A := by
  have E (z:ℝ):inner n z z=
    (1/(((n+2).factorial:ℝ)*((n+1).factorial:ℝ))-
      1/(((n+3).factorial:ℝ)*(n.factorial:ℝ)))*z^(2*n+3):=by
    unfold inner
    rw [show 2*n+3=(n+2)+(n+1) by omega,pow_add]
    rw [←pow_add z (n+3) n,show n+3+n=(n+2)+(n+1) by omega,pow_add]
    ring
  simp_rw [E,intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (by omega : 2*n+3+1≠0),sub_zero]
  unfold w
  rw [show 2*n+3+1=(n+2)+(n+2) by omega,pow_add,
    ←pow_add A (n+1+2) (n+1),show n+1+2+(n+1)=(n+2)+(n+2) by omega,pow_add]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp <;>ring

theorem vol_step {n : ℕ}
    (IH : ∀ A B:ℝ,0≤A→A≤B→vol (n+1) A B=w n A B)
    {A B : ℝ} (HA:0≤A) (HB:A≤B) :
    vol (n+2) A B=w (n+1) A B := by
  have E (z:ℝ) (hz:0≤z) :
      (∫ x in (0:ℝ)..min A z,vol (n+1) x z)=inner n (min A z) z:=by
    have H:0≤min A z:=le_min HA hz
    rw [←inner_integral]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le H] at hx
    exact IH _ _ hx.1 (hx.2.trans (min_le_right _ _))
  have L (z:ℝ) (hz:z∈uIcc 0 A) :
      (∫ x in (0:ℝ)..min A z,vol (n+1) x z)=inner n z z:=by
    rw [uIcc_of_le HA] at hz
    rw [E z hz.1,min_eq_right hz.2]
  have R (z:ℝ) (hz:z∈uIcc A B) :
      (∫ x in (0:ℝ)..min A z,vol (n+1) x z)=inner n A z:=by
    rw [uIcc_of_le HB] at hz
    rw [E z (HA.trans hz.1),min_eq_left hz.1]
  have I1:IntervalIntegrable (fun z=>inner n z z) MeasureTheory.volume 0 A:=(by unfold inner;fun_prop : Continuous (fun z=>inner n z z)).intervalIntegrable _ _
  have I2:IntervalIntegrable (inner n A) MeasureTheory.volume A B:=(by unfold inner;fun_prop : Continuous (inner n A)).intervalIntegrable _ _
  have P:=I1.congr_uIoo (fun z hz=>(L z (uIoo_subset_uIcc_self hz)).symm)
  have Q:=I2.congr_uIoo (fun z hz=>(R z (uIoo_subset_uIcc_self hz)).symm)
  rw [vol,←intervalIntegral.integral_add_adjacent_intervals P Q,
    intervalIntegral.integral_congr L,intervalIntegral.integral_congr R,
    diagonal_integral,upper_integral]
  ring

#print axioms diagonal_integral
#print axioms vol_step
end AdS5CFT4.Perturbative.DoubleLog
