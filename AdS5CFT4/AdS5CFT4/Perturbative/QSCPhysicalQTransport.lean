import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-! Physical finite-coupling Q_{a|i} transport of planar N=4
QSC (Gromov, Levkovich-Maslyuk, Sizov 1504.06640v3,
Eqs.2.5–7,3.2–4). P_a,P^a and the QQ relation are the
literal physical inputs. The unit determinant, explicit
inverse, and actual finite-step propagation are conclusions.
No solution of the nonlinear physical gluing is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev Vec4:=Fin 4→ℂ
abbrev Mat4:=Matrix (Fin 4) (Fin 4) ℂ

def U(p r:Vec4):Mat4:=1+vecMulVec p r
def V(p r:Vec4):Mat4:=1-vecMulVec p r

theorem rank_nilpotent(p r:Vec4)(H:r⬝ᵥp=0):
    vecMulVec p r*vecMulVec p r=0:=by
  rw [vecMulVec_mul_vecMulVec,H,zero_smul]
  ext i j
  simp

theorem U_V(p r:Vec4)(H:r⬝ᵥp=0):U p r*V p r=1:=by
  unfold U V
  simp only [add_mul,mul_sub,one_mul,mul_one,rank_nilpotent p r H]
  abel

theorem V_U(p r:Vec4)(H:r⬝ᵥp=0):V p r*U p r=1:=by
  unfold U V
  simp only [sub_mul,mul_add,one_mul,mul_one,rank_nilpotent p r H]
  abel

theorem U_det(p r:Vec4):det (U p r)=1+r⬝ᵥp:=by
  unfold U
  rw [vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow]

theorem U_det_one(p r:Vec4)(H:r⬝ᵥp=0):det (U p r)=1:=by rw [U_det,H,add_zero]

theorem V_det_one(p r:Vec4)(H:r⬝ᵥp=0):det (V p r)=1:=by
  have E:= congrArg det (U_V p r H)
  rw [det_mul,U_det_one p r H,one_mul,det_one] at E
  exact E

def upper (q:ℂ→Mat4)(u:ℂ):Mat4:=q (u+I/2)
def lower (q:ℂ→Mat4)(u:ℂ):Mat4:=q (u-I/2)
def physicalQ (r:ℂ→Vec4)(q:ℂ→Mat4)(u:ℂ):Vec4:= -(r u ᵥ* upper q u)

def ActualQQ(p r:ℂ→Vec4)(q:ℂ→Mat4):Prop:=
  ∀u:ℂ,upper q u-lower q u= -(vecMulVec (p u) (r u)*upper q u)

theorem transport_iff(p r:ℂ→Vec4)(q:ℂ→Mat4):
    ActualQQ p r q ↔ ∀u,lower q u=U (p u) (r u)*upper q u:=by
  constructor <;> intro H u
  · have E:=H u
    unfold U
    rw [add_mul,one_mul]
    calc
      lower q u=upper q u-(upper q u-lower q u):=by abel
      _=upper q u-(-(vecMulVec (p u) (r u)*upper q u)):=by rw [E]
      _=_:=by abel
  · rw [H u,U,add_mul,one_mul]
    abel

theorem exact_upward(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (R:∀u,r u⬝ᵥp u=0)(u:ℂ):
    upper q u=V (p u) (r u)*lower q u:=by
  rw [(transport_iff p r q).mp H u,←mul_assoc,V_U _ _ (R u),one_mul]

theorem physicalQ_lower_read(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (R:∀u,r u⬝ᵥp u=0)(u:ℂ):
    physicalQ r q u= -(r u ᵥ*lower q u):=by
  unfold physicalQ
  rw [(transport_iff p r q).mp H u,←vecMul_vecMul,U,vecMul_add,vecMul_one,vecMul_vecMulVec,R,
    zero_smul,add_zero]

theorem det_period(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (R:∀u,r u⬝ᵥp u=0)(u:ℂ):
    det (lower q u)=det (upper q u):=by
  rw [(transport_iff p r q).mp H u,det_mul,U_det_one _ _ (R u),one_mul]

def rising(u:ℂ)(n:ℕ):ℂ:=u+(n:ℂ)*I

def backwardChain(p r:ℂ→Vec4)(u:ℂ):ℕ→Mat4
  | 0=>1
  | n+1=>backwardChain p r u n*U (p (rising u n)) (r (rising u n))

def forwardChain(p r:ℂ→Vec4)(u:ℂ):ℕ→Mat4
  | 0=>1
  | n+1=>V (p (rising u n)) (r (rising u n))*forwardChain p r u n

theorem lower_rising_succ(q:ℂ→Mat4)(u:ℂ)(n:ℕ):
    lower q (rising u (n+1))=upper q (rising u n):=by
  unfold upper lower rising
  congr 1
  push_cast
  ring

theorem backward_propagation(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)(u:ℂ)(n:ℕ):
    lower q u=backwardChain p r u n*lower q (rising u n):=by
  induction n with
  | zero =>simp [backwardChain,rising]
  | succ n ih =>
    rw [backwardChain,Matrix.mul_assoc,lower_rising_succ]
    rw [←(transport_iff p r q).mp H (rising u n)]
    exact ih

theorem backward_forward(p r:ℂ→Vec4)(R:∀u,r u⬝ᵥp u=0)(u:ℂ)(n:ℕ):
    backwardChain p r u n*forwardChain p r u n=1:=by
  induction n with
  | zero =>simp [backwardChain,forwardChain]
  | succ n ih =>
    rw [backwardChain,forwardChain,mul_assoc,←mul_assoc (U _ _),U_V _ _ (R _),one_mul,ih]

theorem forward_backward(p r:ℂ→Vec4)(R:∀u,r u⬝ᵥp u=0)(u:ℂ)(n:ℕ):
    forwardChain p r u n*backwardChain p r u n=1:=by
  induction n with
  | zero =>simp [backwardChain,forwardChain]
  | succ n ih =>
    rw [backwardChain,forwardChain,mul_assoc,←mul_assoc (forwardChain p r u n),ih,one_mul,V_U _ _ (R _)]

theorem forward_propagation(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (R:∀u,r u⬝ᵥp u=0)(u:ℂ)(n:ℕ):
    lower q (rising u n)=forwardChain p r u n*lower q u:=by
  rw [backward_propagation p r q H u n,←mul_assoc,forward_backward p r R,one_mul]

theorem backward_det(p r:ℂ→Vec4)(R:∀u,r u⬝ᵥp u=0)(u:ℂ)(n:ℕ):
    det (backwardChain p r u n)=1:=by
  induction n with
  | zero=>simp [backwardChain]
  | succ n ih=>rw [backwardChain,det_mul,ih,U_det_one _ _ (R _),one_mul]

#print axioms transport_iff
#print axioms backward_propagation
#print axioms forward_propagation
#print axioms physicalQ_lower_read
#print axioms backward_det
end AdS5CFT4.Perturbative.QSC.MixedQ
