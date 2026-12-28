import AdS5CFT4.SUSY.DoubleQSwap
/-! Literal finite-N traceless adjoint color matrices, their gauge
conjugation and ordinary color-factor exchange. The grade is carried
only by the actual singleton letter; no assumed character or Haar
projection is used in this cochain-level construction. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Matrix
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
abbrev ColorMat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def adjointColor(N:ℕ):Submodule ℂ (ColorMat N):=
 LinearMap.ker (Matrix.traceLinearMap (Fin N) ℂ ℂ)
def conjMat{N:ℕ}(g:Units (ColorMat N)):Module.End ℂ (ColorMat N) where
 toFun X:=(g:ColorMat N)*X*((g⁻¹:Units (ColorMat N)):ColorMat N)
 map_add' X Y:=by simp [Matrix.mul_add,Matrix.add_mul]
 map_smul' a X:=by simp [mul_smul_comm,smul_mul_assoc]
theorem conj_trace{N:ℕ}(g:Units (ColorMat N))(X:ColorMat N):
 Matrix.trace (conjMat g X)=Matrix.trace X:=by
 change Matrix.trace ((g:ColorMat N)*X*((g⁻¹:Units (ColorMat N)):ColorMat N))=_
 rw [Matrix.trace_mul_comm,←mul_assoc]
 simp
def colorConj{N:ℕ}(g:Units (ColorMat N)):Module.End ℂ (adjointColor N):=
 (conjMat g).restrict (fun X h=>by
   change Matrix.trace (conjMat g X)=0
   rw [conj_trace]
   exact h)
theorem colorConj_actual{N:ℕ}(g:Units (ColorMat N))(X:adjointColor N):
 (colorConj g X:ColorMat N)=(g:ColorMat N)*(X:ColorMat N)*((g⁻¹:Units (ColorMat N)):ColorMat N):=rfl
abbrev ColorPair(N:ℕ):=(↥(adjointColor N)) ⊗[ℂ] (↥(adjointColor N))
def conjugatePair{N:ℕ}(g:Units (ColorMat N)):Module.End ℂ (ColorPair N):=
 TensorProduct.map (colorConj g) (colorConj g)
def colorSwap(N:ℕ):Module.End ℂ (ColorPair N):=
 (TensorProduct.comm ℂ (↥(adjointColor N)) (↥(adjointColor N))).toLinearMap
abbrev ColorDouble(N:ℕ):=DoubleFock ⊗[ℂ] ColorPair N
abbrev COp(N:ℕ):=Module.End ℂ (ColorDouble N)
def letterLift(N:ℕ)(A:DOp):COp N:=TensorProduct.map A LinearMap.id
def gaugeAct{N:ℕ}(g:Units (ColorMat N)):COp N:=TensorProduct.map LinearMap.id (conjugatePair g)
def totalSwap(N:ℕ):COp N:=TensorProduct.map gradedSwap (colorSwap N)
lemma letterLift_read(N:ℕ)(A:DOp)(v:DoubleFock)(w:ColorPair N):
 letterLift N A (v ⊗ₜ[ℂ] w)=A v ⊗ₜ[ℂ] w:=by simp [letterLift]
lemma gaugeAct_read{N:ℕ}(g:Units (ColorMat N))(v:DoubleFock)(w:ColorPair N):
 gaugeAct g (v ⊗ₜ[ℂ] w)=v ⊗ₜ[ℂ] conjugatePair g w:=by simp [gaugeAct]
lemma totalSwap_read(N:ℕ)(v:DoubleFock)(w:ColorPair N):
 totalSwap N (v ⊗ₜ[ℂ] w)=gradedSwap v ⊗ₜ[ℂ] colorSwap N w:=by simp [totalSwap]
theorem lift_comp(N:ℕ)(A B:DOp):letterLift N (A*B)=letterLift N A*letterLift N B:=by
 apply TensorProduct.ext'
 intro v w
 simp only [letterLift_read,Module.End.mul_apply]
theorem lift_add(N:ℕ)(A B:DOp):letterLift N (A+B)=letterLift N A+letterLift N B:=by
 apply TensorProduct.ext'
 intro v w
 simp only [letterLift_read,LinearMap.add_apply,TensorProduct.add_tmul]
theorem lift_zero(N:ℕ):letterLift N 0=0:=by
 apply TensorProduct.ext'
 intro v w
 simp [letterLift_read]
theorem lift_one(N:ℕ):letterLift N 1=1:=by
 apply TensorProduct.ext'
 intro v w
 simp [letterLift_read]
theorem gauge_comm{N:ℕ}(g:Units (ColorMat N))(A:DOp):
 gaugeAct g*letterLift N A=letterLift N A*gaugeAct g:=by
 apply TensorProduct.ext'
 intro v w
 rw [Module.End.mul_apply,Module.End.mul_apply,gaugeAct_read,letterLift_read,letterLift_read,gaugeAct_read]
theorem lift_swap_cross(N:ℕ)(A B:DOp)(h:gradedSwap*A=B*gradedSwap):
 totalSwap N*letterLift N A=letterLift N B*totalSwap N:=by
 apply TensorProduct.ext'
 intro v w
 rw [Module.End.mul_apply,Module.End.mul_apply,letterLift_read,totalSwap_read,totalSwap_read,letterLift_read]
 have E:=LinearMap.congr_fun h v
 change gradedSwap (A v)=B (gradedSwap v) at E
 rw [E]
theorem lift_swap_comm(N:ℕ)(A:DOp)(h:gradedSwap*A=A*gradedSwap):
 totalSwap N*letterLift N A=letterLift N A*totalSwap N:=lift_swap_cross N A A h
theorem lift_comm(N:ℕ)(A B:DOp)(h:A*B=B*A):
 letterLift N A*letterLift N B=letterLift N B*letterLift N A:=by
 rw [←lift_comp,←lift_comp,h]
#print axioms conj_trace
#print axioms colorConj_actual
#print axioms lift_comp
#print axioms gauge_comm
#print axioms lift_swap_cross
end AdS5CFT4.SUSY.Singleton.IndexDifferential
