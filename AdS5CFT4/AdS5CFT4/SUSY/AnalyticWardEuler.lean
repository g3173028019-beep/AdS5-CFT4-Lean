import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic

/-! Actual exterior-algebra Euler operator. A homogeneous
positive-degree odd polynomial annihilated by every constant
odd contraction is zero, rigorously for arbitrary finite
number of odd coordinates. This is the algebraic mechanism
behind the lowest-degree superconformal Ward argument. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard
variable {R:Type*}[Field R][CharZero R]{I:Type*}[Fintype I][DecidableEq I][LinearOrder I]
abbrev OddVec(R I:Type*):=I→R
abbrev Grass(R I:Type*)[Field R]:=ExteriorAlgebra R (OddVec R I)
def oddBasis:Module.Basis I R (OddVec R I):=Pi.basisFun R I
def grassBasis:Module.Basis (Finset I) R (Grass R I):=(oddBasis (R:=R) (I:=I)).ExteriorAlgebra
def gen(i:I):Grass R I:=ExteriorAlgebra.ι R (Pi.single i 1)
def pick(i:I):Grass R I→ₗ[R]Grass R I:=CliffordAlgebra.contractLeft (LinearMap.proj i)
def euler:Grass R I→ₗ[R]Grass R I:=
 ∑i:I,(LinearMap.mulLeft R (gen i)).comp (pick i)
lemma euler_apply(e:Grass R I):euler e=∑i:I,gen i*pick i e:=by
 unfold euler
 simp [LinearMap.sum_apply]
lemma odd_vec_sum(v:OddVec R I):∑i:I,v i • Pi.single i (1:R)=v:=by
 funext j
 rw [Finset.sum_apply]
 simp [Pi.single_apply,smul_eq_mul,mul_ite]
lemma gen_sum(v:OddVec R I):∑i:I,v i • gen i=ExteriorAlgebra.ι R v:=by
 unfold gen
 simp_rw [←map_smul,←map_sum,odd_vec_sum]
lemma gen_anti(i:I)(v:OddVec R I):gen (R:=R) i*ExteriorAlgebra.ι R v=
 -(ExteriorAlgebra.ι R v*gen i):=by
 unfold gen
 exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=R) _ _)
lemma pick_mul_gen(i:I)(v:OddVec R I)(e:Grass R I):
 pick i (ExteriorAlgebra.ι R v*e)=v i • e-ExteriorAlgebra.ι R v*pick i e:=by
 unfold pick
 rw [CliffordAlgebra.contractLeft_ι_mul]
 rfl
lemma euler_gen_mul(v:OddVec R I)(e:Grass R I):
 euler (ExteriorAlgebra.ι R v*e)=ExteriorAlgebra.ι R v*e+ExteriorAlgebra.ι R v*euler e:=by
 rw [euler_apply,euler_apply]
 simp only [pick_mul_gen]
 have H:∀i:I,gen i*(v i • e-ExteriorAlgebra.ι R v*pick i e)=
   (v i • gen i)*e+ExteriorAlgebra.ι R v*(gen i*pick i e):=by
  intro i
  rw [mul_sub,mul_smul_comm,smul_mul_assoc,←mul_assoc,gen_anti,neg_mul,sub_neg_eq_add,mul_assoc]
 simp_rw [H,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,gen_sum]
lemma euler_one:euler (1:Grass R I)=0:=by
 rw [euler_apply]
 have H:∀i:I,pick (R:=R) i (1:Grass R I)=0:=by
  intro i
  exact CliffordAlgebra.contractLeft_one _ _
 simp [H]
theorem euler_wedge(n:ℕ)(v:Fin n→OddVec R I):
 euler (ExteriorAlgebra.ιMulti R n v)=(n:R) • ExteriorAlgebra.ιMulti R n v:=by
 induction n with
 | zero => simp [euler_one]
 | succ n ih =>
   rw [ExteriorAlgebra.ιMulti_succ_apply,euler_gen_mul,ih]
   rw [mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]
lemma euler_basis(s:Finset I):euler (grassBasis (R:=R) s)=(s.card:R) • (grassBasis (R:=R) s):=by
 unfold grassBasis
 rw [ExteriorAlgebra.basis_apply]
 exact euler_wedge _ _

def coeff(e:Grass R I)(s:Finset I):R:=grassBasis.repr e s
lemma basis_sum(e:Grass R I):∑s:Finset I,coeff e s • grassBasis s=e:=grassBasis.sum_repr e

def homogeneous(d:ℕ)(e:Grass R I):Prop:=∀s:Finset I,s.card≠d→coeff e s=0
theorem euler_homogeneous {d:ℕ}{e:Grass R I}(h:homogeneous d e):euler e=(d:R) • e:=by
 calc
  _=euler (∑s:Finset I,coeff e s • grassBasis s):=congrArg euler (basis_sum e).symm
  _=∑s:Finset I,(coeff e s*(s.card:R)) • grassBasis s:=by simp only [map_sum,map_smul,euler_basis,smul_smul]
  _=(d:R) • (∑s:Finset I,coeff e s • grassBasis s):=by
   rw [Finset.smul_sum]
   apply Finset.sum_congr rfl;intro s hs
   by_cases H:s.card=d
   · rw [H,smul_smul,mul_comm]
   · simp [h s H]
  _=_:=by rw [basis_sum]
theorem positive_common_contraction {d:ℕ}{e:Grass R I}(hd:0<d)(h:homogeneous d e)
 (H:∀i:I,pick i e=0):e=0:=by
 have E:=euler_homogeneous h
 rw [euler_apply] at E
 simp only [H,mul_zero,Finset.sum_const_zero] at E
 have D:(d:R)≠0:=by exact_mod_cast hd.ne'
 exact (smul_eq_zero.mp E.symm).resolve_left D
#print axioms euler_wedge
#print axioms euler_homogeneous
#print axioms positive_common_contraction
end AdS5CFT4.SUSY.AnalyticWard
