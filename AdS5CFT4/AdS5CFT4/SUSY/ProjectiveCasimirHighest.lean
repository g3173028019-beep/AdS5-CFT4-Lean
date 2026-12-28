import AdS5CFT4.SUSY.ProjectiveCasimirPairing

/-! Genuine projective inverse-pairing Casimir evaluated on a
given highest-weight representation. The representation's
linear op is allowed on all ambient matrices as notation for
projection, but only brackets of traceless offdiagonal units
are required; no gl(4|4) outer action or Hilbert-space existence
is assumed. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.ProjectiveCasimir
open SharedGrading

def unitParity(i j:I):Bool:=(odd i).xor (odd j)
theorem opposite_bracket(i j:I)(h:i≠j):
 superBracket (unitParity i j) (unitParity j i) (unit i j) (unit j i)=
 D i-(sign i*sign j) • D j:=by
 unfold unitParity
 rw [D_def,D_def]
 cases A:odd i <;>cases B:odd j <;>
  simp [A,B,sign,superBracket,unit,smul_sub,smul_smul] <;> module

variable {V:Type*}[AddCommGroup V][Module ℂ V]
structure Rep(V:Type*)[AddCommGroup V][Module ℂ V] where
 op:Mat→ₗ[ℂ]Module.End ℂ V
 center:op 1=0
 law:∀i j:I,i≠j→
   op (superBracket (unitParity i j) (unitParity j i) (unit i j) (unit j i))=
   superBracket (unitParity i j) (unitParity j i) (op (unit i j)) (op (unit j i))

variable (R:Rep V)
def quadTerm(i j:I):Module.End ℂ V:=
 if i=j then sign i • (R.op (D i)*R.op (D i))
 else sign j • (R.op (unit i j)*R.op (unit j i))
def casimir:Module.End ℂ V:=∑i:I,∑j:I,quadTerm R i j

def eigTerm(lam:I→ℂ)(i j:I):ℂ:=
 if i=j then sign i*(lam i)^2
 else if i<j then sign j*lam i-sign i*lam j else 0
def highestEigen(lam:I→ℂ):ℂ:=∑i:I,∑j:I,eigTerm lam i j
structure Highest(v:V)(lam:I→ℂ):Prop where
 annih:∀i j:I,i<j→R.op (unit i j) v=0
 diagonal:∀i:I,R.op (D i) v=lam i • v

variable {R}{v:V}{lam:I→ℂ}(p:Highest R v lam)
include p
lemma positive_pair(i j:I)(lt:i<j):R.op (unit i j) (R.op (unit j i) v)=
 (lam i-sign i*sign j*lam j) • v:=by
 have E:=congrArg (fun A:Module.End ℂ V=>A v) (R.law i j (ne_of_lt lt))
 rw [opposite_bracket i j (ne_of_lt lt),map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,p.diagonal,p.diagonal,smul_smul,←sub_smul] at E
 have H:=p.annih i j lt
 by_cases z:unitParity i j && unitParity j i <;>
  simpa [superBracket,z,Module.End.mul_apply,H] using E.symm

theorem term_on_highest(i j:I):quadTerm R i j v=eigTerm lam i j • v:=by
 unfold quadTerm eigTerm
 by_cases H:i=j
 · subst j
   simp [LinearMap.smul_apply,Module.End.mul_apply,map_smul,p.diagonal,smul_smul,pow_two,mul_assoc]
 · rw [if_neg H,if_neg H]
   by_cases L:i<j
   · rw [if_pos L,LinearMap.smul_apply,Module.End.mul_apply,positive_pair p i j L,smul_smul]
     congr 1
     have E:sign j*sign j=1:=sign_sq j
     calc
      _=sign j*lam i-sign i*(sign j*sign j)*lam j:=by ring
      _=_:=by rw [E,mul_one]
   · rw [if_neg L,LinearMap.smul_apply,Module.End.mul_apply,p.annih j i (lt_of_le_of_ne (le_of_not_gt L) (Ne.symm H)),map_zero,smul_zero,zero_smul]

theorem casimir_highest:casimir R v=highestEigen lam • v:=by
 unfold casimir highestEigen
 simp_rw [LinearMap.sum_apply,term_on_highest p,←Finset.sum_smul]

theorem highest_center(hv:v≠0):∑i:I,lam i=0:=by
 have E:=congrArg (fun a:Mat=>R.op a v) sum_D
 simp only [map_sum,LinearMap.sum_apply,p.diagonal,R.center,LinearMap.zero_apply,←Finset.sum_smul] at E
 exact (smul_eq_zero.mp E).resolve_right hv

#print axioms opposite_bracket
#print axioms casimir_highest
#print axioms highest_center
end AdS5CFT4.SUSY.Super.ProjectiveCasimir
