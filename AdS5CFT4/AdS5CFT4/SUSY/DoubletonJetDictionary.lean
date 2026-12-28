import AdS5CFT4.SUSY.DoubletonBose
import AdS5CFT4.Perturbative.SL2TraceJets
/-! Genuine coefficient map from the measured tensor Fock primary
to the independently checked finite-color null-line divided jets.
No repeated one-loop/trace integral or assumption of an interacting
operator algebra. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset Matrix Polynomial
open scoped Polynomial
open AdS5CFT4.Perturbative
theorem primary_jet_coefficient(l:ℕ)(k:Fin (l+1)):
 ((-1:ℂ)^l*(l.factorial:ℂ))*primaryCoeff l k*
   (k.val.factorial:ℂ)*((l-k.val).factorial:ℂ)=(SL2.weight l k.val:ℂ):=by
 unfold primaryCoeff SL2.weight
 push_cast
 rw [primary_sign_rev]
 have H:(l.choose k.val:ℂ)*(k.val.factorial:ℂ)*((l-k.val).factorial:ℂ)=(l.factorial:ℂ):=by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k.val≤l by have H:=k.isLt;omega)
 have A:(k.val.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k.val
 have B:((l-k.val).factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (l-k.val)
 rw [←H]
 field_simp [A,B] <;>ring
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def dividedJetRead(s:Finset (Fin 4))(Z:Matrix ι ι ℝ[X])(l:ℕ)(v:DoubleFock):ℂ:=
 ∑k:Fin (l+1),doubleCoord (degreeOcc s s l k) v *
 (k.val.factorial:ℂ)*((l-k.val).factorial:ℂ)*
    ((SL2.jet Z k.val*SL2.jet Z (l-k.val)).trace:ℂ)
theorem primary_dividedJet(s:Finset (Fin 4))(Z:Matrix ι ι ℝ[X])(l:ℕ):
 ((-1:ℂ)^l*(l.factorial:ℂ))*dividedJetRead s Z l (doublePrimary s s l)=
 (SL2.localTrace Z l:ℂ):=by
 unfold dividedJetRead doublePrimary
 simp_rw [degree_coord,Finset.mul_sum]
 unfold SL2.localTrace
 rw [←Fin.sum_univ_eq_sum_range (fun k:ℕ=>SL2.weight l k*(SL2.jet Z k*SL2.jet Z (l-k)).trace)]
 push_cast
 apply sum_congr rfl;intro k hk
 rw [←primary_jet_coefficient l k]
 ring
theorem physical_trace_nonzero(s:Finset (Fin 4))(m:ℕ):
 dividedJetRead s (SL2.scalar m) (2*m) (doublePrimary s s (2*m))≠0:=by
 intro H
 have E:=primary_dividedJet s (SL2.scalar m) (2*m)
 rw [H,mul_zero] at E
 exact (SL2.physical_nonzero m).2 (by exact_mod_cast E.symm)
#print axioms primary_jet_coefficient
#print axioms primary_dividedJet
#print axioms physical_trace_nonzero
end AdS5CFT4.SUSY.Singleton
