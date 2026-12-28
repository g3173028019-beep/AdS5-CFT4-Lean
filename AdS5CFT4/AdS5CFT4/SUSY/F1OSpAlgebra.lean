import AdS5CFT4.SUSY.F1OSpForm
import AdS5CFT4.SUSY.SharedSupercommutator
/-! Physical straight-line real orthosymplectic supermatrix
algebra in the actual 4-component AdS and sphere basis.
No global Wilson-defect QFT or group covering is inferred. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.F1OSp
open SchurKK SharedGrading
abbrev Full:=Matrix (Spin⊕Spin) (Spin⊕Spin) ℂ

def carry (J L B:M):Prop:=J*mbar B=B*L
lemma carry_mul{J L R X Y:M}(hX:carry J L X)(hY:carry L R Y):carry J R (X*Y):=by
 unfold carry at *
 rw [mbar_mul,←mul_assoc,hX,mul_assoc,hY,←mul_assoc]
lemma carry_add{J L X Y:M}(hX:carry J L X)(hY:carry J L Y):carry J L (X+Y):=by
 unfold carry at *
 rw [mbar_add_F1,Matrix.mul_add,Matrix.add_mul,hX,hY]
lemma carry_neg{J L X:M}(hX:carry J L X):carry J L (-X):=by
 unfold carry at *
 rw [mbar_neg,mul_neg,neg_mul,hX]
lemma carry_sub{J L X Y:M}(hX:carry J L X)(hY:carry J L Y):carry J L (X-Y):=by
 rw [sub_eq_add_neg];exact carry_add hX (carry_neg hY)

/-- Simultaneous pseudo-unitarity, compact unitarity and the two
quaternionic real forms, in the true physical basis. -/
def evenCond(A D:M):Prop:=
 carry JA JA A ∧ carry JS JS D ∧ Aᴴ*diracH+diracH*A=0 ∧ Dᴴ+D=0
def oddM(B:M):Full:=fromBlocks 0 B (low B) 0
def evenM(A D:M):Full:=fromBlocks A 0 0 D
def top(B C:M):M:=B*low C+C*low B
def bottom(B C:M):M:=low B*C+low C*B

lemma carry_adjoint{J B:M}(h:carry J J B)(hj:Jᵀ= -J):Bᴴ*J=J*Bᵀ:=by
 have E:=congrArg Matrix.transpose h
 change (J*mbar B)ᵀ=(B*J)ᵀ at E
 rw [Matrix.transpose_mul,Matrix.transpose_mul,hj,mul_neg,neg_mul,neg_inj] at E
 exact E
lemma orthogonality(A D:M)(h:evenCond A D):Aᵀ*K+K*A=0∧Dᵀ*JS+JS*D=0:=by
 have P:=carry_adjoint h.1 JA_skew
 have Q:=carry_adjoint h.2.1 JS_skew
 have E:=eq_neg_of_add_eq_zero_left h.2.2.1
 have F:=eq_neg_of_add_eq_zero_left h.2.2.2
 have X:Aᵀ= -(JA*Aᴴ*JA):=by
  have U:=congrArg (fun X:M=>JA*X) P
  rw [←mul_assoc,←mul_assoc,JA_sq,neg_mul,one_mul] at U
  exact neg_eq_iff_eq_neg.mp U.symm
 have Y:Dᵀ= -(JS*Dᴴ*JS):=by
  have U:=congrArg (fun X:M=>JS*X) Q
  rw [←mul_assoc,←mul_assoc,JS_sq,neg_mul,one_mul] at U
  exact neg_eq_iff_eq_neg.mp U.symm
 have E':JA*K=diracH:=by
  rw [K,←mul_assoc,show JA*diracH= -(diracH*JA) by rw [JA_H_anti,neg_neg],
   neg_mul,mul_assoc,JA_sq,mul_neg,mul_one,neg_neg]
 constructor
 · have H:Aᵀ*K= -(K*A):=by
    calc
     _= -(JA*Aᴴ*(JA*K)):=by rw [X];noncomm_ring
     _= -(JA*(Aᴴ*diracH)):=by rw [E'];noncomm_ring
     _=JA*(diracH*A):=by rw [E,mul_neg,neg_neg]
     _=_:=by rw [←mul_assoc,show JA*diracH= -K by rw [K,JA_H_anti,neg_neg],neg_mul]
   rw [H,neg_add_cancel]
 · rw [Y,F]
   calc
    _=(JS*D)*(JS*JS)+JS*D:=by noncomm_ring
    _=0:=by rw [JS_sq,mul_neg,mul_one,neg_add_cancel]

theorem actual_odd_odd(B C:M):superBracket true true (oddM B) (oddM C)=evenM (top B C) (bottom B C):=by
 simp [superBracket,oddM,evenM,top,bottom,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add]
theorem actual_even_even(A D E F:M):
 superBracket false false (evenM A D) (evenM E F)=evenM (A*E-E*A) (D*F-F*D):=by
 simp [superBracket,evenM,Matrix.fromBlocks_multiply,sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add]
theorem odd_odd_preserves(B C:M)(hB:oddCond B)(hC:oddCond C):evenCond (top B C) (bottom B C):=by
 have b:carry JA JS B:=hB
 have c:carry JA JS C:=hC
 have lB:carry JS JA (low B):=lower_reality B hB
 have lC:carry JS JA (low C):=lower_reality C hC
 refine ⟨carry_add (carry_mul b lC) (carry_mul c lB),carry_add (carry_mul lB c) (carry_mul lC b),?_,?_⟩
 · simp [top,low,Matrix.conjTranspose_mul,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
     Complex.star_def,HstarF,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,smul_add] <;>abel
 · simp [bottom,low,Matrix.conjTranspose_mul,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
     Complex.star_def,HstarF,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_add] <;>abel
theorem even_odd_preserves(A D B:M)(h:evenCond A D)(hb:oddCond B):oddCond (A*B-B*D):=
 carry_sub (carry_mul h.1 (show carry JA JS B from hb)) (carry_mul (show carry JA JS B from hb) h.2.1)
theorem actual_even_odd(A D B:M)(h:evenCond A D):
 superBracket false true (evenM A D) (oddM B)=oddM (A*B-B*D):=by
 have ha:=eq_neg_of_add_eq_zero_left h.2.2.1
 have hd:=eq_neg_of_add_eq_zero_left h.2.2.2
 have H:D*low B-low B*A=low (A*B-B*D):=by
  simp only [low,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,ha,hd,Matrix.mul_neg,Matrix.neg_mul]
  module
 simp only [superBracket,oddM,evenM,Bool.false_and,Bool.false_eq_true,ite_false,
   Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
   sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add,neg_zero,add_zero]
 rw [←sub_eq_add_neg,←sub_eq_add_neg,H]
theorem even_even_preserves(A D E F:M)(h:evenCond A D)(g:evenCond E F):
 evenCond (A*E-E*A) (D*F-F*D):=by
 refine ⟨carry_sub (carry_mul h.1 g.1) (carry_mul g.1 h.1),
  carry_sub (carry_mul h.2.1 g.2.1) (carry_mul g.2.1 h.2.1),?_,?_⟩
 · have a:=eq_neg_of_add_eq_zero_left h.2.2.1
   have e:=eq_neg_of_add_eq_zero_left g.2.2.1
   simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,a,e,Matrix.mul_neg]
   simp only [←Matrix.mul_assoc,a,e,Matrix.neg_mul,neg_neg]
   abel
 · have d:=eq_neg_of_add_eq_zero_left h.2.2.2
   have f:=eq_neg_of_add_eq_zero_left g.2.2.2
   simp [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,d,f] <;>abel

#print axioms orthogonality
#print axioms actual_odd_odd
#print axioms odd_odd_preserves
#print axioms actual_even_odd
#print axioms even_odd_preserves
#print axioms even_even_preserves
end AdS5CFT4.SUSY.IIBSpin.F1OSp
