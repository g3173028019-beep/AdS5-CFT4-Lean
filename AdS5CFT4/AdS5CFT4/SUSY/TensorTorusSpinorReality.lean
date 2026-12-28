import AdS5CFT4.SUSY.TensorTorusSpinorClifford
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
/-! The actual symplectic Majorana--Weyl conjugation on a
six-dimensional chiral Weyl spinor with USp(4) index.
The two quaternionic structures cancel to an involution,
and its fixed vectors are determined by one 2×4 complex
Weyl half. The skew momentum bispinor obeys precisely the
same six-dimensional spin conjugacy. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.TensorSpin

def J:M4:=!![0,0,1,0;0,0,0,1;-1,0,0,0;0,-1,0,0]
def conjMat(A:M4):M4:=fun a b=>star (A a b)
theorem actual_J_sq:J*J=-(1:M4):=by
 ext a b;fin_cases a <;>fin_cases b <;>norm_num [J,Matrix.mul_apply,Fin.sum_univ_four]
theorem actual_J_skew:Jᵀ= -J:=by
 ext a b;fin_cases a <;>fin_cases b <;>norm_num [J]
theorem actual_J_orthogonal:J*Jᵀ=1:=by rw [actual_J_skew,mul_neg,actual_J_sq,neg_neg]
theorem actual_momentum_reality(p:Momentum6):J*conjMat (z6 p)*Jᵀ=z6 p:=by
 ext a b
 fin_cases a <;>fin_cases b <;>
  simp [J,conjMat,z6,skew,eta,etaBar,pauli,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_four,
   Complex.star_def,Complex.conj_I,map_add,map_sub,map_mul] <;>ring

-- R-index mate and sign of the independent, real USp(4) form.
def mate(a:Fin 4):Fin 4:=![2,3,0,1] a
def sign(a:Fin 4):ℂ:=![1,1,-1,-1] a
theorem actual_J_entry(a b:Fin 4):J a b=if b=mate a then sign a else 0:=by
 fin_cases a <;>fin_cases b <;>norm_num [J,mate,sign]
lemma mate_mate(a:Fin 4):mate (mate a)=a:=by fin_cases a <;>rfl
lemma mate_sign(a:Fin 4):sign (mate a)= -sign a:=by
 fin_cases a <;>norm_num [sign,mate]
lemma sign_sq(a:Fin 4):sign a*star (sign a)=1:=by
 fin_cases a <;>norm_num [sign]
abbrev Half:=Fin 2×Fin 4→ℂ
def quaternionic(U:Half):Half:=fun ai=>sign ai.2*star (U (ai.1,mate ai.2))
theorem actual_quaternionic_square(U:Half):quaternionic (quaternionic U)= -U:=by
 funext ai
 rcases ai with ⟨a,i⟩
 simp only [quaternionic,star_mul,mate_mate,mate_sign,star_neg,star_star,Pi.neg_apply]
 calc
  _ = -(sign i*star (sign i)*U (a,i)) := by ring
  _ = _ := by rw [sign_sq,one_mul]
def quaterLinear:Half→ₗ[ℝ]Half where
 toFun:=quaternionic
 map_add':=by intro U V;funext ai;simp [quaternionic,star_add,mul_add]
 map_smul':=by
  intro t U;funext ai
  change sign ai.2 * star ((t:ℂ)*U (ai.1,mate ai.2))=(t:ℂ)*(sign ai.2*star (U (ai.1,mate ai.2)))
  rw [star_mul,Complex.star_def,Complex.conj_ofReal];ring

def realPair (p:Half×Half):Half×Half:=(quaternionic p.2,-quaternionic p.1)
theorem actual_reality_square(p:Half×Half):realPair (realPair p)=p:=by
 rcases p with ⟨U,V⟩
 apply Prod.ext
 · change quaternionic (-quaternionic U)=U
   change quaterLinear (-quaterLinear U)=U
   rw [map_neg];change -quaternionic (quaternionic U)=U
   rw [actual_quaternionic_square,neg_neg]
 · change -quaternionic (quaternionic V)=V
   rw [actual_quaternionic_square,neg_neg]
theorem actual_fixed_iff(p:Half×Half):realPair p=p↔p.2=-quaternionic p.1:=by
 constructor
 · intro H;exact (congrArg Prod.snd H).symm
 · intro H;apply Prod.ext
   · change quaternionic p.2=p.1
     rw [H];change quaterLinear (-quaterLinear p.1)=p.1
     rw [map_neg];change -quaternionic (quaternionic p.1)=p.1
     rw [actual_quaternionic_square,neg_neg]
   · exact H.symm

def pack(p:Half×Half):M4:=fun a b=>![p.1 (0,b),p.1 (1,b),p.2 (0,b),p.2 (1,b)] a
theorem actual_spinor_reality(p:Half×Half):pack (realPair p)=J*conjMat (pack p)*Jᵀ:=by
 ext a b;fin_cases a <;>fin_cases b <;>
 simp [pack,realPair,quaternionic,sign,mate,J,conjMat,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_four]
#print axioms actual_momentum_reality
#print axioms actual_quaternionic_square
#print axioms actual_fixed_iff
#print axioms actual_spinor_reality
end AdS5CFT4.SUSY.TensorSpin
