import AdS5CFT4.Gauge.STUGrandZeroGeometry
/-! Actual fixed-coordinate UV fields, u=1/r. The physical
radial translation used to keep the horizon fixed is unnecessary
for the UV source classification. All log scalar and gauge
response tangent terms scale as u², no logarithmic scalar source. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero
open Real Set Filter
open scoped Topology
def qDot(K:ℝ)(x z:Charge)(i:Fin 3):ℝ:=h K x^2*(2*x i*den x i*z i-x i^2*S x z)
theorem Q_jet(K:ℝ)(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>Q K (path x z t) i) (qDot K x z i) 0:=by
  unfold Q qDot
  apply (((h_jet K x z).pow 2).fun_mul ((path_jet x z i).pow 2)).congr_deriv
  simp only [Pi.pow_apply,path0];ring
def Hi(K u:ℝ)(x:Charge)(i:Fin 3):ℝ:=1+Q K x i*u^2
def Hp(K u:ℝ)(x:Charge):ℝ:=Hi K u x 0*Hi K u x 1*Hi K u x 2
def ls(K u:ℝ)(x z:Charge):ℝ:=
  qDot K x z 0/Hi K u x 0+qDot K x z 1/Hi K u x 1+qDot K x z 2/Hi K u x 2
theorem Hi_pos(K u:ℝ)(x:Charge)(i:Fin 3):0<Hi K u x i:=by
  unfold Hi;have N:=Q_nn K x i;positivity
theorem Hp_pos(K u:ℝ)(x:Charge):0<Hp K u x:=mul_pos
  (mul_pos (Hi_pos K u x 0) (Hi_pos K u x 1)) (Hi_pos K u x 2)
theorem Hi_jet(K u:ℝ)(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>Hi K u (path x z t) i) (u^2*qDot K x z i) 0:=by
  unfold Hi;apply (((Q_jet K x z i).mul_const (u^2)).const_add 1).congr_deriv;ring
theorem Hp_jet(K u:ℝ)(x z:Charge):
    HasDerivAt (fun t=>Hp K u (path x z t)) (u^2*Hp K u x*ls K u x z) 0:=by
  unfold Hp
  apply (((Hi_jet K u x z 0).fun_mul (Hi_jet K u x z 1)).fun_mul (Hi_jet K u x z 2)).congr_deriv
  simp only [path0]
  unfold ls
  field_simp [(Hi_pos K u x 0).ne',(Hi_pos K u x 1).ne',(Hi_pos K u x 2).ne'] <;>ring
theorem logHp_jet(K u:ℝ)(x z:Charge):
    HasDerivAt (fun t=>log (Hp K u (path x z t))) (u^2*ls K u x z) 0:=by
  apply ((Hp_jet K u x z).log (Hp_pos K u _).ne').congr_deriv
  rw [path0];field_simp [(Hp_pos K u x).ne']
def Xuv(K u:ℝ)(x:Charge):ℝ:=exp (log (Hp K u x)/3)
def Cuv(K u:ℝ)(x:Charge):ℝ:=exp (-log (Hp K u x)/6)
def Fuv(K u:ℝ)(x:Charge):ℝ:=(Hp K u x-M K*u^4)*exp (-2*log (Hp K u x)/3)
def Suv(K u:ℝ)(x:Charge)(i:Fin 3):ℝ:=log (Hp K u x)/3-log (Hi K u x i)
def J(K:ℝ)(x:Charge)(i:Fin 3):ℝ:=K^2*h K x*x i
def JDot(K:ℝ)(x z:Charge)(i:Fin 3):ℝ:=K^2*h K x*(den x i*z i-x i*S x z/2)
def Auv(K u:ℝ)(x:Charge)(i:Fin 3):ℝ:=mu K x i-J K x i*u^2/Hi K u x i
def Xcoef(K u:ℝ)(x z:Charge):ℝ:=Xuv K u x*ls K u x z/3
def Ccoef(K u:ℝ)(x z:Charge):ℝ:= -Cuv K u x*ls K u x z/6
def Fcoef(K u:ℝ)(x z:Charge):ℝ:=exp (-2*log (Hp K u x)/3)*
    (Hp K u x-2*(Hp K u x-M K*u^4)/3)*ls K u x z
def Scoef(K u:ℝ)(x z:Charge)(i:Fin 3):ℝ:=ls K u x z/3-qDot K x z i/Hi K u x i
def Acoef(K u:ℝ)(x z:Charge)(i:Fin 3):ℝ:=
  -JDot K x z i/Hi K u x i+J K x i*u^2*qDot K x z i/Hi K u x i^2
theorem Xuv_jet(K u:ℝ)(x z:Charge):
    HasDerivAt (fun t=>Xuv K u (path x z t)) (u^2*Xcoef K u x z) 0:=by
  unfold Xcoef Xuv
  apply ((logHp_jet K u x z).div_const 3).exp.congr_deriv
  rw [path0];ring
theorem Cuv_jet(K u:ℝ)(x z:Charge):
    HasDerivAt (fun t=>Cuv K u (path x z t)) (u^2*Ccoef K u x z) 0:=by
  unfold Ccoef Cuv
  apply ((logHp_jet K u x z).neg.div_const 6).exp.congr_deriv
  simp only [Pi.neg_apply,path0];ring
theorem Fuv_jet(K u:ℝ)(x z:Charge):
    HasDerivAt (fun t=>Fuv K u (path x z t)) (u^2*Fcoef K u x z) 0:=by
  unfold Fuv Fcoef
  apply (((Hp_jet K u x z).sub_const (M K*u^4)).fun_mul
      (((logHp_jet K u x z).const_mul (-2)).div_const 3).exp).congr_deriv
  rw [path0];ring
theorem Suv_jet(K u:ℝ)(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>Suv K u (path x z t) i) (u^2*Scoef K u x z i) 0:=by
  unfold Suv Scoef
  apply (((logHp_jet K u x z).div_const 3).sub
    ((Hi_jet K u x z i).log (Hi_pos K u _ _).ne')).congr_deriv
  rw [path0];ring
theorem J_jet(K:ℝ)(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>J K (path x z t) i) (JDot K x z i) 0:=by
  unfold J JDot
  apply (((h_jet K x z).const_mul (K^2)).fun_mul (path_jet x z i)).congr_deriv
  rw [path0];ring
theorem Auv_jet(K u:ℝ)(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>Auv K u (path x z t) i) (scale K x*B x z i/den x i+u^2*Acoef K u x z i) 0:=by
  unfold Auv Acoef
  apply ((mu_jet K x z i).sub (((J_jet K x z i).mul_const (u^2)).div
    (Hi_jet K u x z i) (Hi_pos K u _ _).ne')).congr_deriv
  rw [path0];field_simp [(Hi_pos K u x i).ne'];ring
theorem raw_J_is_half(K:ℝ)(x z:Charge)(i:Fin 3):
    2*JDot K x z i=deriv (fun t=>charge K (path x z t) i) 0:=by
  rw [(charge_jet K x z i).deriv];unfold JDot;ring
#print axioms Xuv_jet
#print axioms Fuv_jet
#print axioms Suv_jet
#print axioms Auv_jet
end AdS5CFT4.Gauge.STUGrandZero
