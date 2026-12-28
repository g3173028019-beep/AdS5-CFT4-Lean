import AdS5CFT4.Protected.CubicColorPolarization
import AdS5CFT4.Protected.TracelessFourSPO

/-! Literal four-trace symmetric polarization as an endomorphism on two
of its color slots. The double-trace removal uses the independently
measured finite-N SPO projector coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open AdS5CFT4.Protected.OneBridge (spoCoefficient)
variable {N:ℕ}

def crossJ(B C:M N):E N:=left B*right C

def quarticJ(B C:M N):E N:=(2/3:ℂ)•Jordan (jprod B C)+(1/6:ℂ)•(crossJ B C+crossJ C B)
def doubleJ(B C:M N):E N:=(1/3:ℂ)•(trace (B*C)•(1:E N)+vecMulVec (flat C) (flat Bᵀ)+vecMulVec (flat B) (flat Cᵀ))
def spoJ(B C:M N):E N:=quarticJ B C-spoCoefficient N•doubleJ B C

def quarticValue(B C X Y:M N):ℂ:=
 (trace (B*C*X*Y)+trace (B*C*Y*X)+trace (B*X*C*Y)+trace (B*X*Y*C)+trace (B*Y*C*X)+trace (B*Y*X*C))/6

def doubleValue(B C X Y:M N):ℂ:=(trace (B*C)*trace (X*Y)+trace (B*X)*trace (C*Y)+trace (B*Y)*trace (C*X))/3

def spoValue(B C X Y:M N):ℂ:=quarticValue B C X Y-spoCoefficient N*doubleValue B C X Y

lemma trace_dot(A B:M N):flat Aᵀ⬝ᵥflat B=trace (A*B):=by
 simp only [dotProduct,flat,transpose_apply,Fintype.sum_prod_type,trace,diag_apply,Matrix.mul_apply]
 rw [sum_comm]

lemma cross_vec(B C X:M N):crossJ B C*ᵥflat X=flat (B*X*C):=by
 rw [crossJ,←mulVec_mulVec,right_vec,left_vec,Matrix.mul_assoc]

lemma quartic_vec(B C X:M N):quarticJ B C*ᵥflat X=flat ((2/3:ℂ)•jprod (jprod B C) X+(1/6:ℂ)•(B*X*C+C*X*B)):=by
 rw [quarticJ,add_mulVec,smul_mulVec,smul_mulVec,actual_jordan,add_mulVec,cross_vec,cross_vec]
 rfl

lemma double_vec(B C X:M N):doubleJ B C*ᵥflat X=
 flat ((1/3:ℂ)•(trace (B*C)•X+trace (B*X)•C+trace (C*X)•B)):=by
 rw [doubleJ,smul_mulVec,add_mulVec,add_mulVec,smul_mulVec,one_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,trace_dot,trace_dot]
 funext i
 change (1/3:ℂ)*(trace (B*C)*X i.1 i.2+C i.1 i.2*trace (B*X)+B i.1 i.2*trace (C*X))=(1/3:ℂ)*(trace (B*C)*X i.1 i.2+trace (B*X)*C i.1 i.2+trace (C*X)*B i.1 i.2)
 ring

lemma double_action(B C X Y:M N):flat Yᵀ⬝ᵥ(doubleJ B C*ᵥflat X)=doubleValue B C X Y:=by
 rw [double_vec,trace_dot]
 simp only [doubleValue,Matrix.mul_smul,mul_add,trace_smul,trace_add,smul_eq_mul,trace_mul_comm Y X,trace_mul_comm Y C,trace_mul_comm Y B]
 ring

lemma quartic_action(B C X Y:M N):flat Yᵀ⬝ᵥ(quarticJ B C*ᵥflat X)=quarticValue B C X Y:=by
 rw [quartic_vec,trace_dot]
 simp only [quarticValue,jprod,Matrix.smul_mul,Matrix.mul_smul,mul_add,add_mul,trace_smul,trace_add,smul_eq_mul]
 -- Each four-matrix trace is rotated to the actual B-leading word.
 have rot4(A B C D:M N):trace (A*(B*(C*D)))=trace (B*(C*(D*A))) := by
  rw [trace_mul_comm A (B*(C*D))]
  simp only [Matrix.mul_assoc]
 simp only [Matrix.mul_assoc]
 rw [rot4 Y B C X,rot4 Y C B X,rot4 C B X Y,rot4 Y X B C,rot4 X B C Y,
   rot4 Y X C B,rot4 X C B Y,rot4 C B Y X,rot4 Y B X C,rot4 Y C X B,rot4 C X B Y,rot4 X B Y C]
 ring

lemma spo_action(B C X Y:M N):flat Yᵀ⬝ᵥ(spoJ B C*ᵥflat X)=spoValue B C X Y:=by
 rw [spoJ,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,quartic_action,double_action]
 rfl


#print axioms quartic_vec
#print axioms double_vec
#print axioms double_action
#print axioms quartic_action
#print axioms spo_action
end AdS5CFT4.Protected.CubicColor
