import AdS5CFT4.SUSY.RankWallOSpAlgebra
import Mathlib.Data.Matrix.Basis
/-! Concrete even generators are produced by the actual odd
bracket, rather than appended as spectator algebra. Single
real odd matrix entries in a common flavor column give
every elementary symmetric twistor generator (multiply by J);
distinct flavor columns and a unit symplectic paired row give
the compact orthogonal antisymmetric elementary generators.
This is in the genuine preserved real supermatrix carrier.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.RankOSp
open IIBSpin

def elementary(i:T4)(a:F4):SpinFlavor:=Matrix.single i a 1
lemma elementary_real(i:T4)(a:F4):entryReal (elementary i a):=by
 unfold entryReal elementary
 ext r c
 change star (Matrix.single i a (1:ℂ) r c)=Matrix.single i a 1 r c
 by_cases E:i=r <;>by_cases F:a=c <;>simp [Matrix.single,E,F]

lemma J_entry_anti(i j:T4):J j i= -(J i j):=by
 have E:=congrArg (fun M:TMat=>M i j) J_skew
 exact E
theorem symp_generators(i j:T4)(a:F4):
 OSPTop (elementary i a) (elementary j a)=
 -((Matrix.single i j (1:ℂ)+Matrix.single j i 1)*J) ∧
 OSPBottom (elementary i a) (elementary j a)=0:=by
 constructor
 · simp [OSPTop,elementary,Matrix.transpose_single,Matrix.single_mul_single_same]
 · unfold OSPBottom elementary
   simp only [Matrix.transpose_single,Matrix.single_mul_mul_single,one_mul,mul_one,←Matrix.single_add,
      J_entry_anti i j,add_neg_cancel,Matrix.single_zero,neg_zero]

theorem orth_generators(a b:F4)(hab:a≠b):
 OSPTop (elementary (Sum.inl 0) a) (elementary (Sum.inr 0) b)=0 ∧
 OSPBottom (elementary (Sum.inl 0) a) (elementary (Sum.inr 0) b)=
 Matrix.single b a (1:ℂ)-Matrix.single a b 1:=by
 constructor
 · simp [OSPTop,elementary,Matrix.transpose_single,hab,hab.symm]
 · unfold OSPBottom elementary
   simp only [Matrix.transpose_single,Matrix.single_mul_mul_single,one_mul,mul_one]
   have E:J (Sum.inl 0) (Sum.inr 0)=1:=by simp [J,Matrix.one_apply]
   have F:J (Sum.inr 0) (Sum.inl 0)= -1:=by simp [J,Matrix.one_apply]
   simp [E,F,Matrix.single_neg,sub_eq_add_neg,neg_add,add_comm]

/-- On the twistor real form, right multiplication by J yields
an ordinary symmetric matrix, and conversely. This verifies
the sp(4,R) rather than a unitary (1,1) block algebra. -/
theorem symplectic_as_symmetric(A:TMat):
 Aᵀ*J+J*A=0↔(A*J)ᵀ=A*J:=by
 rw [Matrix.transpose_mul,J_skew,Matrix.neg_mul]
 constructor
 · intro h
   have E:=congrArg (fun X:TMat=>X*J) (eq_neg_of_add_eq_zero_left h)
   rw [Matrix.mul_assoc,J_sq,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,neg_inj] at E
   calc
    _= -(J*(J*A*J)):=by rw [E]
    _= -((J*J)*A*J):=by noncomm_ring
    _=_:=by rw [J_sq,Matrix.neg_mul,Matrix.one_mul,Matrix.neg_mul,neg_neg]
 · intro h
   have E:=congrArg (fun X:TMat=>J*X) h
   have F:Aᵀ=J*A*J:=by
    calc
     _=J*(-(J*Aᵀ)):=by rw [Matrix.mul_neg,←Matrix.mul_assoc,J_sq,Matrix.neg_mul,Matrix.one_mul,neg_neg]
     _=J*(A*J):=E
     _=_:=by noncomm_ring
   rw [F,Matrix.mul_assoc (J*A) J J,J_sq,Matrix.mul_neg,Matrix.mul_one,neg_add_cancel]

#print axioms symp_generators
#print axioms orth_generators
#print axioms symplectic_as_symmetric
end AdS5CFT4.SUSY.Super.RankOSp
