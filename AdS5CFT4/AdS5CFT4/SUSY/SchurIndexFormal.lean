import AdS5CFT4.SUSY.SchurLetterLimit
import AdS5CFT4.SUSY.IndexSmallFugacity
import Mathlib.RingTheory.PowerSeries.Basic
/-! Genuine graded small-fugacity formal Schur exponent and PE. At each
degree the full plethystic winding index is finite; no analytic tail or
large-N truncation is assumed. Beem et al. (5.70) with t=sqrt(q). -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset PowerSeries IndexHaar
abbrev PS:=PowerSeries ℂ
def letterCoeff(a:ℂ)(n:ℕ):ℂ:=if n=0 then 0 else if n%2=1 then a+a⁻¹ else -2
def letterSeries(a:ℂ):PS:=PowerSeries.mk (letterCoeff a)
theorem physical_letter_series(a:ℂ):
 (1-(PowerSeries.X:PS)^2)*letterSeries a=PowerSeries.C (a+a⁻¹)*PowerSeries.X-PowerSeries.C 2*(PowerSeries.X:PS)^2:=by
  ext n
  rw [sub_mul,one_mul,map_sub,map_sub]
  cases n with
  | zero=>norm_num [letterSeries,PowerSeries.coeff_mul,PowerSeries.coeff_X_pow,PowerSeries.coeff_X,letterCoeff,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
  | succ n=>cases n with
    | zero=>norm_num [letterSeries,PowerSeries.coeff_mul,PowerSeries.coeff_X_pow,PowerSeries.coeff_X,letterCoeff,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
    | succ n=>
      change PowerSeries.coeff (n+2) (letterSeries a)-PowerSeries.coeff (n+2) ((PowerSeries.X:PS)^2*letterSeries a)=_
      rw [PowerSeries.coeff_X_pow_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_X,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
      simp only [letterSeries,PowerSeries.coeff_mk]
      cases n with
      | zero=>norm_num [letterCoeff]
      | succ n=>
        have P:(n+1+2)%2=(n+1)%2:=by omega
        have R:n+1+2≠1:=by omega
        have S:n+1+2≠2:=by omega
        simp [letterCoeff,P,R,S]
/-- The coefficient of the log PE: every positive winding d|n appears. -/
def exponentCoeff(a:ℂ)(x:Tor 2)(n:ℕ):ℂ:=
 ∑d∈range n,if (d+1)∣n then adj (d+1:ℤ) x*letterCoeff (a^(d+1)) (n/(d+1))/(d+1:ℂ) else 0
def exponentSeries(a:ℂ)(x:Tor 2):PS:=PowerSeries.mk (exponentCoeff a x)
/-- n=0..∞ graded PE coefficients via the true finite coefficient
expansion of exp(E). Since E has constant term zero, powers m>n do not
contribute to degree n. -/
def PEcoeff(a:ℂ)(x:Tor 2)(n:ℕ):ℂ:=
 ∑m∈range (n+1),PowerSeries.coeff n (exponentSeries a x^m)/(m.factorial:ℂ)
def Lf(a:ℂ)(n:ℕ):ℂ:=a^n+(a^n)⁻¹
def S4(x:Tor 2):ℂ:=adj 4 x
theorem exp0(a:ℂ)(x:Tor 2):exponentCoeff a x 0=0:=by simp [exponentCoeff]
theorem exp1(a:ℂ)(x:Tor 2):exponentCoeff a x 1=Lf a 1*A x:=by
 norm_num [exponentCoeff,letterCoeff,Lf,A,Finset.sum_range_succ] <;>ring
theorem exp2(a:ℂ)(x:Tor 2):exponentCoeff a x 2= -2*A x+Lf a 2*B x/2:=by
 norm_num [exponentCoeff,letterCoeff,Lf,A,B,Finset.sum_range_succ] <;>ring
theorem exp3(a:ℂ)(x:Tor 2):exponentCoeff a x 3=Lf a 1*A x+Lf a 3*C3 x/3:=by
 norm_num [exponentCoeff,letterCoeff,Lf,A,C3,Finset.sum_range_succ] <;>ring
theorem exp4(a:ℂ)(x:Tor 2):exponentCoeff a x 4= -2*A x-B x+Lf a 4*S4 x/4:=by
 norm_num [exponentCoeff,letterCoeff,Lf,A,B,S4,Finset.sum_range_succ] <;>ring
#print axioms physical_letter_series
#print axioms exp4
end AdS5CFT4.SUSY.Schur
