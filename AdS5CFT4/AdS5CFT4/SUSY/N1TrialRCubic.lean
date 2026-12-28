import AdS5CFT4.SUSY.N1TrialRMax
/-! The actual selected N=4 cubic superpotential in the N=1
description is proportional to Tr X[Y,Z]. The trial Cartan
charges read from the singleton act by infinitesimal scaling
of the full finite-colour matrices. This checks directly that
the superpotential constraint is the physical charge-two
constraint, not simply a relation between assigned labels.
A-maximization of the full interacting SCFT assumes the
Intriligator–Wecht Ward theorem and the allowed mixing plane
contains all candidate Abelian flavour directions. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.N1Trial
open Matrix
abbrev ColourMat (N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def cbr {N:ℕ}(X Y:ColourMat N):ColourMat N:=X*Y-Y*X
def W {N:ℕ}(X Y Z:ColourMat N):ℂ:=(X*cbr Y Z).trace
def dW {N:ℕ}(X Y Z dX dY dZ:ColourMat N):ℂ:=
 (dX*cbr Y Z+X*cbr dY Z+X*cbr Y dZ).trace
lemma cbr_smul_left{N:ℕ}(a:ℂ)(X Y:ColourMat N):
 cbr (a • X) Y=a • cbr X Y:=by simp [cbr,smul_sub,smul_mul_assoc]
lemma cbr_smul_right{N:ℕ}(a:ℂ)(X Y:ColourMat N):
 cbr X (a • Y)=a • cbr X Y:=by simp [cbr,smul_sub,mul_smul_comm]
theorem actual_cubic_weight{N:ℕ}(r s t:ℂ)(X Y Z:ColourMat N):
 dW X Y Z (r • X) (s • Y) (t • Z)=(r+s+t)*W X Y Z:=by
 unfold dW W
 rw [cbr_smul_left,cbr_smul_right,smul_mul_assoc,mul_smul_comm,mul_smul_comm]
 simp [Matrix.trace_add,Matrix.trace_smul,add_mul]
theorem true_superpotential_variation{N:ℕ}(x y:ℝ)(X Y Z:ColourMat N):
 dW X Y Z ((1+(charge x y 1:ℂ)) • X)
 ((1+(charge x y 2:ℂ)) • Y) ((1+(charge x y 3:ℂ)) • Z)=2*W X Y Z:=by
 rw [actual_cubic_weight]
 congr 1
 exact_mod_cast three_scalar_charges x y
/-- At colour rank two the actual cubic is not identically zero.
Hence the charge constraint is necessary, not just sufficient
for every selected finite matrix configuration. -/
def X2:ColourMat 2:=!![0,1;0,0]
def Y2:ColourMat 2:=!![0,0;1,0]
def Z2:ColourMat 2:=!![1,0;0,-1]
theorem actual_W2:W X2 Y2 Z2=2:=by
 norm_num [W,cbr,X2,Y2,Z2,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
theorem actual_constraint_iff(r s t:ℂ):
 (∀X Y Z:ColourMat 2,dW X Y Z (r • X) (s • Y) (t • Z)=2*W X Y Z)
 ↔r+s+t=2:=by
 constructor
 · intro E
   have h:=E X2 Y2 Z2
   rw [actual_cubic_weight,actual_W2] at h
   linear_combination h/2
 · intro E X Y Z
   rw [actual_cubic_weight,E]
open AdS5CFT4.Gauge.Anomaly
theorem actual_su_trial_max(N:ℕ)(h:2≤N):
 IsLocalMax (trialPair (adjointDim N)) ((2/3:ℝ),2/3) ∧
 ∀p:ℝ×ℝ,IsLocalMax (trialPair (adjointDim N)) p→p=(2/3,2/3):=by
 have E:=actual_adjoint_rank N (by omega)
 have Q:0<adjointDim N:=by
  have B:4≤N*N:=by nlinarith
  rw [pow_two] at E
  omega
 exact ⟨actual_local_max _,fun p hp=>actual_unique_local_max Q p hp⟩
#print axioms true_superpotential_variation
#print axioms actual_W2
#print axioms actual_constraint_iff
#print axioms actual_su_trial_max
end AdS5CFT4.SUSY.Singleton.N1Trial
