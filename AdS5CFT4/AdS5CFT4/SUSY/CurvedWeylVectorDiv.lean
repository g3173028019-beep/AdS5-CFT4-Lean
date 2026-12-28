import AdS5CFT4.SUSY.CurvedWeylVectorGeometry
import AdS5CFT4.SUSY.CurvedWeylEulerAlgebra
/-! Actual product derivative for the curved Euler currents
and their τ-weighted versions. The contracted Bianchi identity
and covariant scalar-Hessian commutator are explicit standard
geometric inputs on the derivative jets of the original curved
fields; no flat third-partial substitution is made. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
local notation "M" => Matrix Ix Ix ℝ
def TensorJetAt(F:TensorField)(x:Vec)(d:M):Prop:=
 ∀i j,HasDerivAt (fun s=>F (shift x i s) i j) (d i j) 0
def slope(F:TensorField)(T:Scalar4)(x:Vec)(d:M)(i:Ix):ℝ:=
 ∑j:Ix,(d i j*T.d x j+F x i j*T.h x i j)
def contract(A B:M):ℝ:=∑i:Ix,∑j:Ix,A i j*B i j
def dotCurrent(F:TensorField)(T:Scalar4)(x:Vec):ℝ:=
 ∑i:Ix,T.d x i*vecCurrent F T x i
lemma actual_current_line(F:TensorField)(T:Scalar4)(x:Vec)(d:M)(J:TensorJetAt F x d)(i:Ix):
 HasDerivAt (fun s=>vecCurrent F T (shift x i s) i) (slope F T x d i) 0:=by
 have A:=HasDerivAt.fun_sum (u:=Finset.univ) (fun (j:Ix) _=>(J i j).fun_mul (grad_line T x i j))
 simpa [vecCurrent,slope,shift0,mul_comm,mul_left_comm,mul_assoc,add_comm] using A
theorem actual_current_div(F:TensorField)(T:Scalar4)(x:Vec)(d:M)(J:TensorJetAt F x d):
 div0 (vecCurrent F T) x=
 (∑j:Ix,(∑i:Ix,d i j)*T.d x j)+contract (F x) (T.h x):=by
 unfold div0
 simp_rw [(actual_current_line F T x d J _).deriv,slope,Finset.sum_add_distrib]
 unfold contract
 congr 1
 rw [Finset.sum_comm]
 simp [Finset.sum_mul]
theorem actual_tau_line(F:TensorField)(T:Scalar4)(x:Vec)(d:M)(J:TensorJetAt F x d)(i:Ix):
 HasDerivAt (fun s=>T.field (shift x i s)*vecCurrent F T (shift x i s) i)
 (T.d x i*vecCurrent F T x i+T.field x*slope F T x d i) 0:=by
 simpa [shift0] using (scalar_line T x i).fun_mul (actual_current_line F T x d J i)
lemma dot_expand(F:TensorField)(T:Scalar4)(x:Vec):
 dotCurrent F T x=∑i:Ix,∑j:Ix,F x i j*T.d x i*T.d x j:=by
 unfold dotCurrent vecCurrent
 simp_rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring
theorem actual_tau_current_div(F:TensorField)(T:Scalar4)(x:Vec)(d:M)(J:TensorJetAt F x d):
 div0 (fun y i=>T.field y*vecCurrent F T y i) x=
 dotCurrent F T x+T.field x*div0 (vecCurrent F T) x:=by
 unfold div0 dotCurrent
 simp_rw [(actual_tau_line F T x d J _).deriv,(actual_current_line F T x d J _).deriv,
  Finset.sum_add_distrib,Finset.mul_sum]
theorem Einstein_contract(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η):
 contract (EinsteinUp g x) (T.h x)=EinsteinHess (ric g x) (T.h x):=by
 unfold contract EinsteinHess inn2 box
 simp_rw [actual_EinsteinUp g x base]
 simp [box,Fin.sum_univ_succ,flat,δ,sign]
 ring
theorem HessDiff_contract(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η)(normal:metricPart g x=0):
 contract (HessDiffUp g T x) (T.h x)=hessNorm (T.h x)-(box (T.h x))^2:=by
 unfold contract hessNorm
 simp_rw [actual_HessDiffUp g T x normal base]
 simp [Fin.sum_univ_succ,flat,δ,sign,box]
 ring
theorem GradNorm_contract(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η):
 contract (GradNormUp g T x) (T.h x)=minkNorm (T.d x)*box (T.h x):=by
 unfold contract
 simp_rw [actual_GradNormUp g T x base]
 simp [Fin.sum_univ_succ,flat,δ,sign,box]
 ring
/-- Contracted geometric Bianchi on the actual contravariant
Einstein tensor derivative at the normal point. -/
theorem actual_G_div(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η)(normal:metricPart g x=0)
 (d:M)(J:TensorJetAt (EinsteinUp g) x d)(B:∀j:Ix,∑i:Ix,d i j=0):
 covDiv g (vecCurrent (EinsteinUp g) T) x=EinsteinHess (ric g x) (T.h x):=by
 rw [actual_normal_div g _ x normal,actual_current_div _ T x d J]
 simp [B,Einstein_contract g T x base]
/-- Actual commuted covariant scalar-Hessian divergence input,
∇_i(∇^i∇^jτ−g^{ij}□τ)=Ric^{jk}∂_kτ, in the normal chart. -/
theorem actual_V_div(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η)(normal:metricPart g x=0)
 (d:M)(J:TensorJetAt (HessDiffUp g T) x d)
 (C:∀j:Ix,∑i:Ix,d i j=∑k:Ix,sign j*sign k*ric g x j k*T.d x k):
 covDiv g (vecCurrent (HessDiffUp g T) T) x=
 hessNorm (T.h x)-(box (T.h x))^2+mixedHess (T.d x) (ric g x):=by
 rw [actual_normal_div g _ x normal,actual_current_div _ T x d J,HessDiff_contract g T x base normal]
 simp_rw [C,Finset.sum_mul]
 simp [mixedHess,Fin.sum_univ_succ]
 ring
#print axioms actual_current_div
#print axioms actual_tau_current_div
#print axioms actual_G_div
#print axioms actual_V_div
end AdS5CFT4.SUSY.CurvedWeyl
