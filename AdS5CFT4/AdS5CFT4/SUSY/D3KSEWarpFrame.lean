import AdS5CFT4.Moduli.D3WarpConnection
/-! Actual extremal D3 orthonormal frame in original ten
Cartesian coordinates; reuse independently proved warped
metric connection. A=log(H)/4, e^μ=e^(−A)dx^μ,
e^a=e^A dy^a. Only local C¹ warp jets needed here. -/
noncomputable section
namespace AdS5CFT4.SUSY.D3WarpKSE
open Real Matrix BigOperators
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Warp
open Ix
def sg:Ix→ℝ|p _=> -1|t _=>1
def frameScale(A:ℝ)(i:Ix):ℝ:=exp (sg i*A)
def inverseScale(A:ℝ)(i:Ix):ℝ:=exp (-sg i*A)
def grad(d:Fin 6→ℝ):Ix→ℝ|p _=>0|t a=>d a
def hgrad(A:ℝ)(d:Fin 6→ℝ)(a:Fin 6):ℝ:=exp (-A)*d a
lemma scale_inv(A:ℝ)(i:Ix):frameScale A i*inverseScale A i=1:=by
 unfold frameScale inverseScale
 rw [←exp_add,show sg i*A+-sg i*A=0 by ring,exp_zero]
theorem actual_coframe_metric(A:ℝ)(i j:Ix):
 metric A i j=if i=j then frameScale A i^2*(match i with|p a=>Warp.η a|t _=>1) else 0:=by
 cases i <;>cases j <;>simp [metric,frameScale,sg,ηm,kd,pow_two,←exp_add]
 all_goals split_ifs <;>simp_all <;>ring_nf <;>simp
lemma inverseScale_deriv{A:D3Transverse→ℝ}{y:D3Transverse}{d:Fin 6→ℝ}
 (H:∀a,HasDerivAt (fun s:ℝ=>A (y+s•transverseAxis a)) (d a) 0)(k b:Ix):
 coordD k (fun q=>inverseScale (A q) b) y=(-sg b)*grad d k*inverseScale (A y) b:=by
 cases k
 · simp [coordD,grad]
 · rename_i i
   unfold coordD inverseScale grad cartesianPartial
   have E:=((H i).const_mul (-sg b)).exp
   have D:=E.deriv
   simpa [mul_comm,mul_left_comm,mul_assoc] using D
/-- Ω^a_b(E_k) from actual coordinate Levi-Civita connection
and actual directional derivative of inverse orthonormal frame. -/
def actualUpper(A:D3Transverse→ℝ)(y:D3Transverse)(k a b:Ix):ℝ:=
 frameScale (A y) a*inverseScale (A y) k*inverseScale (A y) b*connection A y a k b+
 (if a=b then frameScale (A y) a*inverseScale (A y) k*
   coordD k (fun q=>inverseScale (A q) b) y else 0)
def upper(A:ℝ)(d:Fin 6→ℝ):Ix→Ix→Ix→ℝ
 | p k,p i,t a=> -kd i k*hgrad A d a
 | p k,t a,p i=> ηm k i*hgrad A d a
 | t k,t a,t b=>kd a k*hgrad A d b-kd b k*hgrad A d a
 | _,_,_=>0
theorem actual_frame_connection{A:D3Transverse→ℝ}{y:D3Transverse}{d:Fin 6→ℝ}
 (H:∀a,HasDerivAt (fun s:ℝ=>A (y+s•transverseAxis a)) (d a) 0)(k a b:Ix):
 actualUpper A y k a b=upper (A y) d k a b:=by
 unfold actualUpper
 rw [connection_components H,inverseScale_deriv H]
 cases k <;>cases a <;>cases b <;>
  simp [upper,Γ,frameScale,inverseScale,sg,grad,hgrad,kd,ηm,Real.exp_neg,mul_assoc] <;>
  repeat' split_ifs <;> try subst_vars <;>simp_all
 all_goals try ring
 all_goals try { rw [←Real.exp_add]; ring_nf }
 all_goals try { field_simp; ring_nf }
 all_goals try { simp [←Real.exp_add] <;> ring }
 all_goals rw [show Real.exp (A y*4)=Real.exp (A y)^4 by
   rw [show A y*4=(A y+A y)+(A y+A y) by ring];simp only [Real.exp_add];ring]
 all_goals field_simp
#print axioms actual_coframe_metric
#print axioms inverseScale_deriv
#print axioms actual_frame_connection
end AdS5CFT4.SUSY.D3WarpKSE
