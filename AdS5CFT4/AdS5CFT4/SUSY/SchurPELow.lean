import AdS5CFT4.SUSY.SchurIndexFormal
/-! Low PE coefficient readout for an arbitrary formal series with
vanishing constant term. Separating the generic coefficient algebra
avoids expanding the physical color/letter trace. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset PowerSeries
def formalCoeff(P:PS)(n:ℕ):ℂ:=
 ∑m∈range (n+1),PowerSeries.coeff n (P^m)/(m.factorial:ℂ)
theorem generic_coeff(P:PS)(H:PowerSeries.coeff 0 P=0):
 let E1:=PowerSeries.coeff 1 P;let E2:=PowerSeries.coeff 2 P
 let E3:=PowerSeries.coeff 3 P;let E4:=PowerSeries.coeff 4 P
 formalCoeff P 0=1 ∧ formalCoeff P 1=E1 ∧ formalCoeff P 2=E2+E1^2/2 ∧
 formalCoeff P 3=E3+E1*E2+E1^3/6 ∧
 formalCoeff P 4=E4+E1*E3+E2^2/2+E1^2*E2/2+E1^4/24:=by
  dsimp only
  repeat' constructor
  all_goals
    norm_num [formalCoeff,pow_succ,PowerSeries.coeff_mul,PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,H] <;>ring
theorem actual_PE(a:ℂ)(x:IndexHaar.Tor 2):
 let E1:=exponentCoeff a x 1;let E2:=exponentCoeff a x 2
 let E3:=exponentCoeff a x 3;let E4:=exponentCoeff a x 4
 PEcoeff a x 0=1 ∧ PEcoeff a x 1=E1 ∧ PEcoeff a x 2=E2+E1^2/2 ∧
 PEcoeff a x 3=E3+E1*E2+E1^3/6 ∧
 PEcoeff a x 4=E4+E1*E3+E2^2/2+E1^2*E2/2+E1^4/24:=by
 have G:=generic_coeff (exponentSeries a x) (by simp [exponentSeries,exp0])
 simp only [exponentSeries,PowerSeries.coeff_mk] at G
 exact G
#print axioms actual_PE
end AdS5CFT4.SUSY.Schur
