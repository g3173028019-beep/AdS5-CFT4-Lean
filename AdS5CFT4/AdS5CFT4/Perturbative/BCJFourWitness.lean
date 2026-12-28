import AdS5CFT4.Perturbative.BCJFourKLT
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
/-! # Nonzero physical four-graviton component
Choose a real 90-degree scattering configuration, complex circular
gluon polarizations, and identical left/right copy. Each resulting
rank-one external polarization is symmetric, transverse, traceless:
this selects actual spin-two polarizations rather than a scalar or
antisymmetric-tensor state. No general gravitational derivation
beyond the stated tree KLT input is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCJFour

def tensor (e : V) : Matrix (Fin 4) (Fin 4) ℂ := fun i j=>e i*e j

theorem tensor_symmetric (e : V) (i j : Fin 4) :
    tensor e i j=tensor e j i := by unfold tensor;ring
theorem tensor_trace (e : V) :
    tensor e 0 0-tensor e 1 1-tensor e 2 2-tensor e 3 3=dot e e := rfl
theorem tensor_transverse (p e : V) (H : dot p e=0) (j : Fin 4) :
    p 0*tensor e 0 j-p 1*tensor e 1 j-p 2*tensor e 2 j-p 3*tensor e 3 j=0 := by
  unfold tensor
  unfold dot at H
  linear_combination (e j)*H

def P : V := ![1,0,0,1]
def Q : V := ![1,0,0,-1]
def R : V := ![-1,-1,0,0]
def W : V := ![-1,1,0,0]
def E : V := ![0,1,Complex.I,0]
def F : V := ![0,1,-Complex.I,0]
def G : V := ![0,0,Complex.I,1]
def H : V := ![0,0,-Complex.I,1]

def witness : State where
  p:=P
  q:=Q
  r:=R
  w:=W
  e:=E
  f:=F
  g:=G
  h:=H
  conserve:=by ext i;fin_cases i <;>norm_num [P,Q,R,W,Pi.add_apply,Pi.neg_apply]
  np:=by norm_num [dot,P]
  nq:=by norm_num [dot,Q]
  nr:=by norm_num [dot,R]
  nw:=by norm_num [dot,W]
  ep:=by norm_num [dot,E,P]
  fq:=by norm_num [dot,F,Q]
  gr:=by norm_num [dot,G,R]
  hw:=by norm_num [dot,H,W]

theorem polarization_null : dot E E=0 ∧ dot F F=0 ∧ dot G G=0 ∧ dot H H=0 := by
  norm_num [dot,E,F,G,H,Complex.I_mul_I]

theorem witness_mandelstam : S witness=4 ∧ T witness= -2 ∧ U witness= -2 := by
  norm_num [S,T,U,witness,dot,P,Q,R,W,Pi.add_apply]
theorem witness_numerators : nS witness=0 ∧ nT witness=32 ∧ nU witness= -32 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [nS,nT,nU,rawS,rawT,rawU,qS,qT,qU] <;>
    rw [cubic_expand] <;>
    norm_num [S,T,U,witness,dot,P,Q,R,W,E,F,G,H,contact,Pi.add_apply,
      Complex.I_mul_I] <;>ring_nf <;>norm_num [Complex.I_sq]

theorem witness_nonzero_copy : doubleCopy witness witness=klt witness witness ∧
    doubleCopy witness witness= -1024 := by
  rcases witness_mandelstam with ⟨s,t,u⟩
  rcases witness_numerators with ⟨a,b,c⟩
  refine ⟨actual_KLT _ _ ⟨rfl,rfl,rfl,rfl⟩ ?_ ?_ ?_,?_⟩
  · rw [s];norm_num
  · rw [t];norm_num
  · rw [u];norm_num
  · norm_num [doubleCopy,s,t,u,a,b,c]

end AdS5CFT4.Perturbative.BCJFour
#print axioms AdS5CFT4.Perturbative.BCJFour.witness_nonzero_copy
#print axioms AdS5CFT4.Perturbative.BCJFour.tensor_transverse
