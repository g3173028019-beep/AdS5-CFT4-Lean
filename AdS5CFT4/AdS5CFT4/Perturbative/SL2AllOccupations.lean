import AdS5CFT4.Perturbative.SL2LightRay
import AdS5CFT4.Perturbative.HarmonicAngular
import Mathlib.Data.Nat.Choose.Basic
/-! Actual arbitrary scalar two-site derivative occupation under
the one-loop collinear light-ray kernel: no assignment of the
1/r transfer coefficients. Use actual binomial Taylor expansion
and integer Beta integrals. Source Beisert hep-th/0307015,
closed sl(2) sector and original kernel as in SL2LightRay. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset Real
open scoped Interval

def mon(k l:ℕ)(x y:ℝ):ℝ:=x^k*y^l
def shiftLeg(k l:ℕ)(x y a:ℝ):ℝ:=(mon k l x y-mon k l ((1-a)*x+a*y) y)/a

theorem beta_transfer(k r:ℕ)(R:r<k):
    (k.choose (r+1):ℝ)*HarmonicCut.B r (k-(r+1))=1/(r+1:ℝ):=by
  rw [HarmonicCut.beta_factorial,show r+(k-(r+1))+1=k by omega]
  have F:(k.choose (r+1):ℝ)*((r+1).factorial:ℝ)*((k-(r+1)).factorial:ℝ)=(k.factorial:ℝ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (n:=k) (k:=r+1) (by omega)
  rw [Nat.factorial_succ] at F
  push_cast at F
  have A:((k.factorial:ℕ):ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [A] 
  linear_combination F

def transferTerm(k l r:ℕ)(x y a:ℝ):ℝ:=
  (k.choose (r+1):ℝ)*x^(k-(r+1))*y^(l+(r+1))*(a^r*(1-a)^(k-(r+1)))

theorem actual_shift_expansion(k l:ℕ)(x y a:ℝ)(A:a≠0):
    shiftLeg k l x y a=mon k l x y*((1-(1-a)^k)/a)-
      ∑ r∈range k,transferTerm k l r x y a:=by
  unfold shiftLeg mon
  rw [add_comm ((1-a)*x) (a*y),add_pow,sum_range_succ']
  simp only [pow_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,one_mul]
  rw [mul_pow]
  have E:∀r∈range k,
      (a*y)^(r+1)*((1-a)*x)^(k-(r+1))*(k.choose (r+1):ℝ)*y^l/a=
        transferTerm k l r x y a:=by
    intro r R
    unfold transferTerm
    rw [mul_pow,mul_pow,pow_succ a,pow_add y]
    field_simp [A] <;> ring
  rw [add_mul,sub_add_eq_sub_sub,sub_div,sub_div,sum_mul,sum_div,sum_congr rfl E]
  ring

theorem transfer_integral(k l r:ℕ)(x y:ℝ)(R:r<k):
    (∫ a in 0..1,transferTerm k l r x y a)=
      x^(k-(r+1))*y^(l+r+1)/(r+1:ℝ):=by
  unfold transferTerm
  rw [intervalIntegral.integral_const_mul,←HarmonicCut.B,show l+(r+1)=l+r+1 by omega]
  calc
    _=(x^(k-(r+1))*y^(l+r+1))*((k.choose (r+1):ℝ)*HarmonicCut.B r (k-(r+1))):=by ring
    _=_:=by rw [beta_transfer k r R];ring

theorem shiftLeg_eval(k l:ℕ)(x y:ℝ):
    (∫ a in 0..1,shiftLeg k l x y a)=(harmonic k:ℝ)*mon k l x y-
      ∑ r∈range k, x^(k-(r+1))*y^(l+r+1)/(r+1:ℝ):=by
  have E:Continuous (fun a:ℝ=>mon k l x y*∑j∈range k,(1-a)^j):=by fun_prop
  have F:∀r:ℕ,Continuous (transferTerm k l r x y):=by intro r;unfold transferTerm;fun_prop
  rw [show (∫ a in 0..1,shiftLeg k l x y a)=
      ∫ a in 0..1,mon k l x y*(∑ j∈range k,(1-a)^j)-
        ∑r∈range k,transferTerm k l r x y a by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro a A
    rw [actual_shift_expansion k l x y a A.1.ne',removable k A.1.ne'] ]
  rw [intervalIntegral.integral_sub (E.intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun i _=>F i)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (f:=fun r=>transferTerm k l r x y)]
  · rw [show (∫ a in 0..1,∑ j∈range k,(1-a)^j)=(harmonic k:ℝ) by
      rw [←beta_integral k]
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro a A
      exact (removable k A.1.ne').symm]
    rw [sum_congr rfl (fun r R=>transfer_integral k l r x y (mem_range.mp R))]
    ring
  · intro r _;exact (F r).intervalIntegrable _ _

#print axioms shiftLeg_eval
end AdS5CFT4.Perturbative.SL2
