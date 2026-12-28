import AdS5CFT4.SUSY.D3KSEWarpFrame
import AdS5CFT4.SUSY.D3KSEWarpClifford
/-! True ten-dimensional orthonormal spin connection
contracted from the independently checked actual frame
Levi-Civita coefficient. No gamma term fitted from BPS. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Finset
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Warp
open AdS5CFT4.SUSY.D3WarpKSE
open Ix
def matTot(f:Ix→M32):M32:=(∑i,f (p i))+(∑a,f (t a))
def mSign:Ix→ℝ|p i=>Warp.η i|t _=>1
def raised:Ix→M32|p i=>(Warp.η i:ℂ) • P i|t a=>N a
def spinRead(A:ℝ)(d:Fin 6→ℝ)(k:Ix):M32:=(1/4:ℂ) • matTot (fun a=>
 matTot (fun b=>((mSign a*D3WarpKSE.upper A d k a b:ℝ):ℂ) • (raised a*raised b)))
def actualSpin(A:D3Transverse→ℝ)(y:D3Transverse)(k:Ix):M32:=(1/4:ℂ) • matTot (fun a=>
 matTot (fun b=>((mSign a*actualUpper A y k a b:ℝ):ℂ) • (raised a*raised b)))
theorem actual_spin_read{A:D3Transverse→ℝ}{y:D3Transverse}{d:Fin 6→ℝ}
 (H:∀a,HasDerivAt (fun s:ℝ=>A (y+s•transverseAxis a)) (d a) 0)(k:Ix):
 actualSpin A y k=spinRead (A y) d k:=by
 unfold actualSpin spinRead
 simp_rw [actual_frame_connection H]
lemma eta_c_sq(i:Fin 4):(Warp.η i:ℂ)*(Warp.η i:ℂ)=1:=by exact_mod_cast sign_sq i
lemma world_spin_core(A:ℝ)(d:Fin 6→ℝ)(k:Fin 4)(i:Fin 4)(a:Fin 6):
 (((mSign (p i))*D3WarpKSE.upper A d (p k) (p i) (t a):ℝ):ℂ) • (raised (p i)*raised (t a))=
 if i=k then -(hgrad A d a:ℂ) • (P k*N a) else 0:=by
 by_cases E:i=k
 · subst i
   simp only [mSign,D3WarpKSE.upper,kd,if_true,one_mul,raised,smul_mul_assoc,smul_smul]
   push_cast
   rw [neg_one_mul]
   rw [show (Warp.η k:ℂ)*(-(hgrad A d a:ℂ))*(Warp.η k:ℂ)= -(hgrad A d a:ℂ) by
    calc _= -((Warp.η k:ℂ)*(Warp.η k:ℂ))*(hgrad A d a:ℂ):=by ring
         _=_:=by rw [eta_c_sq];ring]
 · simp [mSign,D3WarpKSE.upper,kd,raised,E]
lemma mixed_spin_core(A:ℝ)(d:Fin 6→ℝ)(k:Fin 4)(i:Fin 4)(a:Fin 6):
 (((mSign (t a))*D3WarpKSE.upper A d (p k) (t a) (p i):ℝ):ℂ) • (raised (t a)*raised (p i))=
 if i=k then -(hgrad A d a:ℂ) • (P k*N a) else 0:=by
 by_cases E:i=k
 · subst i
   simp only [mSign,D3WarpKSE.upper,ηm,if_true,one_mul,raised,mul_smul_comm,smul_smul]
   push_cast
   rw [show (Warp.η k:ℂ)*(hgrad A d a:ℂ)*(Warp.η k:ℂ)=(hgrad A d a:ℂ) by
    calc _=((Warp.η k:ℂ)*(Warp.η k:ℂ))*(hgrad A d a:ℂ):=by ring
         _=_:=by rw [eta_c_sq,one_mul]]
   rw [show N a*P k= -(P k*N a) by rw [PN_anti,neg_neg],smul_neg,neg_smul]
 · simp [mSign,D3WarpKSE.upper,ηm,raised,E,Ne.symm E]
theorem world_spin(A:ℝ)(d:Fin 6→ℝ)(k:Fin 4):
 spinRead A d (p k)=(-1/2:ℂ) • (P k*slash (hgrad A d)):=by
 unfold spinRead matTot
 simp_rw [world_spin_core,mixed_spin_core]
 simp only [D3WarpKSE.upper,mul_zero,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,zero_add,add_zero]
 rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i a=>if i=k then -(hgrad A d a:ℂ) • (P k*N a) else 0)]
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
 unfold slash
 simp_rw [Finset.mul_sum,mul_smul_comm,Finset.smul_sum]
 rw [←Finset.sum_add_distrib,Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro a ha
 module
lemma transverse_core(A:ℝ)(d:Fin 6→ℝ)(k a b:Fin 6):
 (((mSign (t a))*D3WarpKSE.upper A d (t k) (t a) (t b):ℝ):ℂ) • (raised (t a)*raised (t b))=
 ((if a=k then hgrad A d b else 0):ℂ) • (N a*N b)-
 ((if b=k then hgrad A d a else 0):ℂ) • (N a*N b):=by
 simp [mSign,D3WarpKSE.upper,kd,raised,ite_mul,sub_smul]
theorem transverse_spin(A:ℝ)(d:Fin 6→ℝ)(k:Fin 6):
 spinRead A d (t k)=(1/4:ℂ) • (N k*slash (hgrad A d)-slash (hgrad A d)*N k):=by
 unfold spinRead matTot
 simp_rw [transverse_core]
 simp only [D3WarpKSE.upper,mul_zero,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero,zero_add,add_zero]
 simp_rw [Finset.sum_sub_distrib]
 rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
  (f:=fun a b=>((if a=k then hgrad A d b else 0):ℂ) • (N a*N b))]
 simp only [apply_ite,Complex.ofReal_zero,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 unfold slash
 simp_rw [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
#print axioms actual_spin_read
#print axioms world_spin
#print axioms transverse_spin
end AdS5CFT4.SUSY.IIBSpin.WarpD3
