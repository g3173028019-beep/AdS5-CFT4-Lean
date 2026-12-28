import AdS5CFT4.SUSY.BPSRoots
import AdS5CFT4.SUSY.IndexBPSLetters
/-! # Actual selected one-sixteenth-BPS root of the real supertwistor algebra
Reconstruct the lost small physical root against the CP3 matrix algebra.
Using the three unit rotation planes, the diagonal internal generator here
is defined from the same doubled spin weights whose exterior six was
checked in IndexBPSLetters. The radial adjoint pair and the grade-zero
central identity are not inferred from the free cohomological enumeration. -/
open Matrix Finset
noncomputable section
namespace AdS5CFT4.SUSY.IndexQ
open SharedGrading Super Super.BPS
def jL:SMat:=(1/2:ℂ) • (diagEntry (tM 0)-diagEntry (tM 1))
def rot(q:Fin 3→ℂ):FMat:=Matrix.diagonal fun i↦(∑ k,q k*(spinW i k:ℂ))/2
def totalR:SMat:=evenM 0 (rot fun _↦1)
def Q:SMat:=Matrix.single (tM 0) (.inr (0:Fin 4)) 1
def Qadj:SMat:= -Matrix.single (.inr (0:Fin 4)) (tM 0) 1
theorem anticommutator:superBracket true true Q Qadj= -(diagEntry (tM 0)+diagEntry (.inr 0)):=by
  simp [superBracket,Q,Qadj,diagEntry,add_comm]
theorem hamiltonian:
    energy-(2:ℂ) • jL-totalR=(2:ℂ) • superBracket true true Q Qadj+(1/2:ℂ) • (1:SMat):=by
  rw [anticommutator];ext i j
  rcases i with (i|i)|i <;>rcases j with (j|j)|j <;>fin_cases i <;>fin_cases j <;>
    norm_num [energy,jL,totalR,evenM,tP,tM,fP,fM,diagEntry,rot,spinW,Matrix.diagonal_apply,Matrix.single,Matrix.one_apply,Fin.sum_univ_two,Fin.sum_univ_three,smul_eq_mul]
#print axioms hamiltonian
end AdS5CFT4.SUSY.IndexQ
