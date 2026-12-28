import AdS5CFT4.SUSY.IndexHolonomyRoot
/-! The compact cylinder time is measured by the actual
energy Cartan of the same PSU frame. In units of the sphere
radius, the two CKS branches have half-energy; the protected
Boltzmann generator is E−J1−J2−ΣR, not ordinary E alone.
Here the actual odd-root weights verify exactly the trivial
protected-time holonomy. This does not construct an arbitrary
complex-metric Euclidean KSE or select a bulk thermal filling.
-/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.IndexHolonomy
open SharedGrading Super Super.BPS IndexQ
def gapMatrix:SMat:=energy-(2:ℂ) • jL-totalR
def gapWeight(i:IX):ℂ:=gapMatrix i i
theorem energy_root:
 energy (tM 0) (tM 0)= -(1/2:ℂ)∧energy (.inr 0) (.inr 0)=0:=by
 constructor <;>norm_num [energy,diagEntry,tP,tM,Matrix.single_apply,Fin.sum_univ_two,smul_eq_mul]
theorem actual_time_weights:
 gapWeight (tM 0)=gapWeight (.inr 0):=by
 unfold gapWeight gapMatrix
 rw [hamiltonian,anticommutator]
 norm_num [diagEntry,Matrix.single_apply,Matrix.one_apply,tM,smul_eq_mul]
def timeH(β:ℂ):SMat:=Matrix.diagonal fun i=>Complex.exp (-β*gapWeight i)
def timeInv(β:ℂ):SMat:=Matrix.diagonal fun i=>Complex.exp (β*gapWeight i)
theorem actual_time_trivial(β:ℂ):
 timeH β*IndexQ.Q*timeInv β=IndexQ.Q:=by
 ext i j
 simp only [timeH,timeInv,Matrix.mul_diagonal,Matrix.diagonal_mul,Q,Matrix.single_apply]
 have E:-β*gapWeight (.inr 0)+β*gapWeight (.inr 0)=0:=by ring
 by_cases h:i=tM 0 <;>by_cases k:j=(.inr (0:Fin 4):IX) <;>
 simp [h,k,eq_comm,←Complex.exp_add,actual_time_weights,E]
theorem actual_time_adjoint_trivial(β:ℂ):
 timeH β*IndexQ.Qadj*timeInv β=IndexQ.Qadj:=by
 ext i j
 simp only [timeH,timeInv,Matrix.mul_diagonal,Matrix.diagonal_mul,Qadj,
   Matrix.neg_apply,Matrix.single_apply]
 have E:-β*gapWeight (.inr 0)+β*gapWeight (.inr 0)=0:=by ring
 by_cases h:i=(.inr (0:Fin 4):IX) <;>by_cases k:j=tM 0 <;>simp [h,k,eq_comm,←Complex.exp_add,actual_time_weights,E]
#print axioms energy_root
#print axioms actual_time_weights
#print axioms actual_time_trivial
#print axioms actual_time_adjoint_trivial
end AdS5CFT4.SUSY.IndexHolonomy
