import AdS5CFT4.Protected.MixedExchangeLift
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! For each integer p=m+2, normalize the genuine Newton kernel by
its actual outward flux on the auxiliary unit sphere in 2p+2
Euclidean dimensions. The already checked arbitrary-dimensional
Riesz star-triangle integral now computes the full flat lift of the
selected mixed scalar source. No effective contact ansatz. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Shadow
open scoped Topology

lemma charge_gt(m:ℕ):1<(charge m:ℝ):=by unfold charge;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]
lemma dimension_eq(m:ℕ):total m=2*(charge m+1):=by unfold total aux charge;omega
lemma dimension_half(m:ℕ):(total m:ℝ)/2=(charge m:ℝ)+1:=by rw [dimension_eq];push_cast;ring

def sphereArea(m:ℕ):ℝ:=((volume:Measure (E (total m))).toSphere).real univ
def newtonCoeff(m:ℕ):ℝ:=Gamma (charge m:ℝ)/(4*π^((charge m:ℝ)+1))
lemma newton_pos(m:ℕ):0<newtonCoeff m:=by unfold newtonCoeff;exact div_pos (Gamma_pos_of_pos (lt_trans zero_lt_one (charge_gt m))) (by positivity)

theorem actual_aux_sphere_area(m:ℕ):sphereArea m=2*π^((charge m:ℝ)+1)/Gamma ((charge m:ℝ)+1):=by
 have H:Module.finrank ℝ (E (total m))=2*(charge m+1):=by simpa [E] using dimension_eq m
 have P:0<(charge m:ℝ)+1:=by positivity
 have N:0≤π^(charge m+1)/((charge m+1).factorial:ℝ):=by positivity
 unfold sphereArea
 rw [Measure.toSphere_real_apply_univ,Measure.real,InnerProductSpace.volume_ball_of_dim_even H]
 simp only [ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal N,H]
 rw [show (π:ℝ)^((charge m:ℝ)+1)=π^(charge m+1) by norm_cast]
 have G:Gamma ((charge m:ℝ)+1)=((charge m).factorial:ℝ):=Gamma_nat_eq_factorial _
 rw [G,Nat.factorial_succ];push_cast
 field_simp [show ((charge m).factorial:ℝ)≠0 by positivity,P.ne'] <;>ring

def newton(m:ℕ)(r:ℝ):ℝ:=newtonCoeff m*r^(-2*(charge m:ℝ))
lemma newton_jet(m:ℕ){r:ℝ}(hr:0<r):HasDerivAt (newton m)
 (newtonCoeff m*(-2*(charge m:ℝ))*r^(-2*(charge m:ℝ)-1)) r:=by
 unfold newton
 convert (Real.hasDerivAt_rpow_const (p:=(-2*(charge m:ℝ))) (x:=r) (Or.inl hr.ne')).const_mul (newtonCoeff m) using 1
 ring

theorem actual_newton_flux(m:ℕ){r:ℝ}(hr:0<r):
 -sphereArea m*r^((total m:ℝ)-1)*deriv (newton m) r=1:=by
 rw [(newton_jet m hr).deriv,actual_aux_sphere_area]
 have P:0<(charge m:ℝ):=lt_trans zero_lt_one (charge_gt m)
 have G:=Gamma_add_one P.ne'
 unfold newtonCoeff
 rw [G]
 calc _= (-(2*π^((charge m:ℝ)+1)/((charge m:ℝ)*Gamma (charge m:ℝ)))* (Gamma (charge m:ℝ)/(4*π^((charge m:ℝ)+1))*(-2*(charge m:ℝ))))*
        (r^((total m:ℝ)-1)*r^(-2*(charge m:ℝ)-1)):=by ring
      _=_:=by
        rw [←Real.rpow_add hr,show (total m:ℝ)-1+(-2*(charge m:ℝ)-1)=0 by rw [dimension_eq];push_cast;ring,rpow_zero]
        field_simp [P.ne',(Gamma_pos_of_pos P).ne',show π^((charge m:ℝ)+1)≠0 by positivity] <;>ring

def density(m:ℕ)(z:ℝ)(u a b:E 4)(Y:E (total m)):ℝ:=
 newtonCoeff m*tripleRiesz (charge m:ℝ) 2 (charge m:ℝ) (lift m z u) (lift m 0 a) (lift m 0 b) Y

def liftedResponse(m:ℕ)(z:ℝ)(u a b:E 4):ℝ:=z^(charge m:ℝ)*∫ Y:E (total m),density m z u a b Y
lemma star_charge_coefficient(m:ℕ):newtonCoeff m*starCoeff (total m) (charge m:ℝ) 2 (charge m:ℝ)=1/(4*((charge m:ℝ)-1)):=by
 have P:0<(charge m:ℝ)-1:=sub_pos.mpr (charge_gt m)
 have G:=Gamma_add_one P.ne'
 rw [show (charge m:ℝ)-1+1=charge m by ring] at G
 unfold newtonCoeff starCoeff
 rw [dimension_half,show (charge m:ℝ)+1-(charge m:ℝ)=1 by ring,show (charge m:ℝ)+1-2=(charge m:ℝ)-1 by ring]
 norm_num [Gamma_one,show Gamma 2=1 by simpa using Gamma_nat_eq_factorial 1]
 field_simp [P.ne',(Gamma_pos_of_pos P).ne',(Gamma_pos_of_pos (lt_trans zero_lt_one (charge_gt m))).ne',show π^((charge m:ℝ)+1)≠0 by positivity]
 rw [G]

lemma density_L1(m:ℕ){z:ℝ}(hz:0<z)(u:E 4){a b:E 4}(hab:a≠b):Integrable (density m z u a b):=by
 have P:1<(charge m:ℝ):=charge_gt m
 unfold density
 exact (actual_star_L1 (n:=total m) (charge m:ℝ) 2 (charge m:ℝ) (by positivity) (by norm_num) (by positivity)
   (by rw [dimension_half];linarith) (by rw [dimension_half];linarith) (by rw [dimension_half];linarith)
   (by rw [dimension_eq];push_cast;ring) _ _ _ (lift_separate m z hz u a) (lift_separate m z hz u b) (boundary_distinct m hab)).const_mul _
lemma actual_edge_shape(m:ℕ)(z:ℝ)(u a b:E 4):
 starEdges (n:=total m) (charge m:ℝ) 2 (charge m:ℝ) (lift m z u) (lift m 0 a) (lift m 0 b)=
 (dist a b^2)^(-1:ℝ)*(dist u b^2+z^2)^(-((charge m:ℝ)-1))*(dist u a^2+z^2)^(-1:ℝ):=by
 unfold starEdges
 rw [dimension_half,show (charge m:ℝ)+1-(charge m:ℝ)=1 by ring,show (charge m:ℝ)+1-2=(charge m:ℝ)-1 by ring]
 have R(d x:ℝ)(hd:0≤d):d^(-2*x)=(d^2)^(-x):=by rw [←Real.rpow_two,←Real.rpow_mul hd];congr 1;ring
 rw [R _ _ dist_nonneg,R _ _ dist_nonneg,R _ _ dist_nonneg,dist_comm (lift m 0 b) (lift m z u),lift_dist,lift_dist,lift_dist]
 simp only [sub_self,zero_pow (by decide:2≠0),zero_add,sub_zero]
 rw [add_comm (z^2) (dist u b^2),add_comm (z^2) (dist u a^2)]

theorem actual_lifted_solution(m:ℕ){z:ℝ}(hz:0<z)(u:E 4){a b:E 4}(hab:a≠b):
 liftedResponse m z u a b=AdS5CFT4.Protected.MixedExchange.Bulk.reduced (charge m:ℝ) a b z u:=by
 have P:=charge_gt m
 unfold liftedResponse density
 rw [integral_const_mul,actual_star_triangle (n:=total m) (charge m:ℝ) 2 (charge m:ℝ) (by positivity) (by norm_num) (by positivity)
   (by rw [dimension_half];linarith) (by rw [dimension_half];linarith) (by rw [dimension_half];linarith)
   (by rw [dimension_eq];push_cast;ring) _ _ _ (lift_separate m z hz u a) (lift_separate m z hz u b) (boundary_distinct m hab)]
 rw [←mul_assoc (newtonCoeff m),star_charge_coefficient,actual_edge_shape]
 unfold AdS5CFT4.Protected.MixedExchange.Bulk.reduced Extreme.leg Extreme.bulk genK
 rw [one_mul,one_mul]
 have Z:z^(1:ℝ)*z^((charge m:ℝ)-1)=z^(charge m:ℝ):=by rw [←Real.rpow_add hz];congr 1;ring
 rw [←Z,show (dist a b^2)^(-1:ℝ)=(dist a b^2)⁻¹ by rw [Real.rpow_neg (sq_nonneg _),Real.rpow_one]]
 field_simp [(dist_pos.mpr hab).ne',sub_ne_zero.mpr P.ne'] <;>ring
#print axioms actual_aux_sphere_area
#print axioms actual_newton_flux
#print axioms actual_lifted_solution
end AdS5CFT4.Protected.Witten.MixedExchange
