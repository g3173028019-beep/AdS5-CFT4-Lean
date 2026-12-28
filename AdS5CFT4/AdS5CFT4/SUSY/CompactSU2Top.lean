import AdS5CFT4.SUSY.CompactMixedLowEigen
import AdS5CFT4.SUSY.CompactMixedSU
/-! Genuine rank-two top traceless exterior mode in the
U(2) entry coordinates. The trace cubic is exactly three
times the wedge of off-diagonal entries and diagonal
difference. The orthogonal trace projector on the occupied
three-dimensional traceless space is independently measured,
not assumed from color representation counting. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
def u:F 2:=X 2 0 1
def v:F 2:=X 2 1 0
def w:F 2:=X 2 0 0-X 2 1 1
def top:F 2:=u*(v*w)
def hatF(p:Color 2):F 2:=X 2 p.1 p.2-(if p.1=p.2 then (1/2:ℂ) • TrΨ 2 else 0)
lemma x_sq(i j:Fin 2):X 2 i j*X 2 i j=0:=by
 rw [X_read];exact ExteriorAlgebra.ι_sq_zero _
lemma u_sq:u*u=0:=x_sq 0 1
lemma v_sq:v*v=0:=x_sq 1 0
lemma w_sq:w*w=0:=by
 unfold w
 rw [X_read,X_read]
 change ((ExteriorAlgebra.ι ℂ) (DerivativeFermion.basis (mode (0,0)))-
     (ExteriorAlgebra.ι ℂ) (DerivativeFermion.basis (mode (1,1))))*
   ((ExteriorAlgebra.ι ℂ) (DerivativeFermion.basis (mode (0,0)))-
     (ExteriorAlgebra.ι ℂ) (DerivativeFermion.basis (mode (1,1))))=0
 rw [←map_sub]
 exact ExteriorAlgebra.ι_sq_zero _
lemma vu:v*u= -(u*v):=X_anti 1 0 0 1
lemma wu:w*u= -(u*w):=by
 unfold w u
 rw [sub_mul,mul_sub,X_anti 0 0 0 1,X_anti 1 1 0 1]
 abel
lemma wv:w*v= -(v*w):=by
 unfold w v
 rw [sub_mul,mul_sub,X_anti 0 0 1 0,X_anti 1 1 1 0]
 abel
lemma top_action(p:Color 2):DerivativeFermion.A (mode p) top=
  δ p (0,1) • (v*w)-δ p (1,0) • (u*w)+(δ p (0,0)-δ p (1,1)) • (u*v):=by
 unfold top u v w
 rw [X_read,X_read,X_read,X_read]
 rw [DerivativeFermion.car_mul,DerivativeFermion.car_mul,map_sub,DerivativeFermion.A_letter,
   DerivativeFermion.A_letter]
 have H(q:Color 2):DerivativeFermion.δ (mode p) (mode q)=δ p q:=by
  rcases p with ⟨a,b⟩;rcases q with ⟨i,j⟩
  simp [δ,DerivativeFermion.δ,mode,Prod.mk.injEq]
 simp only [H,mul_sub,mul_smul_comm,smul_mul_assoc,smul_sub,sub_smul,smul_smul]
 simp only [mul_one,mul_assoc]
 abel
lemma hatF_00:hatF (0,0)=(1/2:ℂ) • w:=by
 unfold hatF TrΨ w
 simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
 module
lemma hatF_11:hatF (1,1)= -(1/2:ℂ) • w:=by
 unfold hatF TrΨ w
 simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
 module
lemma hatF_01:hatF (0,1)=u:=by simp [hatF,u]
lemma hatF_10:hatF (1,0)=v:=by simp [hatF,v]
lemma u_uw:u*(u*w)=0:=by rw [←mul_assoc,u_sq,zero_mul]
lemma u_uv:u*(u*v)=0:=by rw [←mul_assoc,u_sq,zero_mul]
lemma v_vw:v*(v*w)=0:=by rw [←mul_assoc,v_sq,zero_mul]
lemma v_uv:v*(u*v)=0:=by rw [←mul_assoc,vu,neg_mul,mul_assoc,v_sq,mul_zero,neg_zero]
lemma w_uw:w*(u*w)=0:=by rw [←mul_assoc,wu,neg_mul,mul_assoc,w_sq,mul_zero,neg_zero]
lemma w_vw:w*(v*w)=0:=by rw [←mul_assoc,wv,neg_mul,mul_assoc,w_sq,mul_zero,neg_zero]
lemma v_uw:v*(u*w)= -top:=by rw [←mul_assoc,vu,neg_mul,mul_assoc];rfl
lemma w_uv:w*(u*v)=top:=by
 rw [←mul_assoc,wu,neg_mul,mul_assoc,wv,mul_neg,neg_neg]
 rfl
theorem occupied_projector(p q:Color 2):
 hatF p*DerivativeFermion.A (mode q) top=
  (δ p q-(if p.1=p.2∧q.1=q.2 then (1/2:ℂ) else 0)) • top:=by
 rcases p with ⟨i,j⟩;rcases q with ⟨a,b⟩
 fin_cases i <;>fin_cases j <;>fin_cases a <;>fin_cases b <;>
   norm_num [top_action,δ,Prod.mk.injEq,hatF_00,hatF_11,hatF_01,hatF_10,
    mul_smul_comm,smul_mul_assoc,smul_smul,u_uw,u_uv,v_vw,v_uv,w_uw,w_vw,v_uw,w_uv,show u*(v*w)=top from rfl]
theorem top_nonzero:top≠0:=by
 intro E
 have A:=top_action (0,1)
 rw [E,map_zero] at A
 norm_num [δ] at A
 have B:=congrArg (DerivativeFermion.A (mode (1,0))) A
 rw [map_zero] at B
 have J:DerivativeFermion.A (mode (1,0)) (v*w)=w:=by
  unfold v w
  rw [X_read,X_read,X_read,DerivativeFermion.car_mul,map_sub,DerivativeFermion.A_letter,DerivativeFermion.A_letter]
  norm_num [mode,DerivativeFermion.δ]
 rw [J] at B
 have D:=congrArg (DerivativeFermion.A (mode (0,0))) B
 rw [map_zero] at D
 unfold w at D
 rw [map_sub,A_X,A_X] at D
 norm_num at D
lemma rotate_x(i j a b c d:Fin 2):
 X 2 i j*(X 2 a b*X 2 c d)=X 2 a b*(X 2 c d*X 2 i j):=by
 rw [←mul_assoc,X_anti i j a b,neg_mul,mul_assoc,X_anti i j c d,mul_neg,neg_neg]
theorem trace_top:DerivativeFermion.W 1 2=(3:ℂ) • top:=by
 rw [DerivativeFermion.W_expand]
 change (∑a:Fin 2,∑b:Fin 2,∑c:Fin 2,X 2 a b*(X 2 b c*X 2 c a))=_
 simp only [Fin.sum_univ_two]
 have A:X 2 0 0*(X 2 0 0*X 2 0 0)=0:=by rw [←mul_assoc,x_sq,zero_mul]
 have B:X 2 1 1*(X 2 1 1*X 2 1 1)=0:=by rw [←mul_assoc,x_sq,zero_mul]
 have E1:X 2 0 0*(X 2 0 1*X 2 1 0)=X 2 0 1*(X 2 1 0*X 2 0 0):=rotate_x 0 0 0 1 1 0
 have E2:X 2 1 0*(X 2 0 0*X 2 0 1)=X 2 0 1*(X 2 1 0*X 2 0 0):=by rw [rotate_x 1 0 0 0 0 1,E1]
 have N1:X 2 0 1*(X 2 1 1*X 2 1 0)= -(X 2 0 1*(X 2 1 0*X 2 1 1)):=by rw [X_anti 1 1 1 0,mul_neg]
 have N2:X 2 1 0*(X 2 0 1*X 2 1 1)= -(X 2 0 1*(X 2 1 0*X 2 1 1)):=by
  rw [←mul_assoc,X_anti 1 0 0 1,neg_mul,mul_assoc]
 have N3:X 2 1 1*(X 2 1 0*X 2 0 1)= -(X 2 0 1*(X 2 1 0*X 2 1 1)):=by
  rw [rotate_x 1 1 1 0 0 1,N2]
 rw [A,B,E1,E2,N1,N2,N3]
 unfold top u v w
 simp only [mul_neg,neg_mul,mul_sub,zero_add,add_zero]
 module
#print axioms occupied_projector
#print axioms top_nonzero
#print axioms trace_top
end AdS5CFT4.SUSY.CompactMixed
