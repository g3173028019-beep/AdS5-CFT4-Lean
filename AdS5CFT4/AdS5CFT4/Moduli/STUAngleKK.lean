import AdS5CFT4.Moduli.STUParameters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Three independent genuine S⁵ plane rotations use the same Cartan
charges as the STU fields. Work in the nondegenerate polar chart.
The standard ten-dimensional metric uplift ansatz is a separate
physical input here; we do not claim full flux consistent truncation.
The actual tangent norm, gauge covariance and Routh reduction give
the boundary R-charge normalization A_R=A/L. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU.KK
open Real
open scoped BigOperators
def planeMap (mu phi:Charge)(a:Fin 3)(b:Fin 2):ℝ:=
  if b=0 then mu a*cos (phi a) else mu a*sin (phi a)
def planeJet(mu phi dmu dphi:Charge)(a:Fin 3)(b:Fin 2):ℝ:=
  if b=0 then dmu a*cos (phi a)-mu a*sin (phi a)*dphi a
  else dmu a*sin (phi a)+mu a*cos (phi a)*dphi a
theorem actual_plane_jet {mu phi:ℝ→Charge}{s:ℝ}{dmu dphi:Charge}
    (hm:∀a,HasDerivAt (fun t=>mu t a) (dmu a) s)
    (hp:∀a,HasDerivAt (fun t=>phi t a) (dphi a) s)(a:Fin 3)(b:Fin 2):
    HasDerivAt (fun t=>planeMap (mu t) (phi t) a b) (planeJet (mu s) (phi s) dmu dphi a b) s:=by
  unfold planeMap planeJet
  split_ifs
  · apply ((hm a).fun_mul ((hp a).cos)).congr_deriv;ring
  · apply ((hm a).fun_mul ((hp a).sin)).congr_deriv;ring
theorem true_sphere(mu phi:Charge):
    (∑a:Fin 3,∑b:Fin 2,planeMap mu phi a b^2)=∑a,mu a^2:=by
  apply Finset.sum_congr rfl;intro a _
  rw [Fin.sum_univ_two]
  norm_num [planeMap]
  linear_combination (mu a)^2*cos_sq_add_sin_sq (phi a)
theorem true_plane_norm(mu phi dmu dphi:Charge)(a:Fin 3):
    ∑b:Fin 2,planeJet mu phi dmu dphi a b^2=(dmu a)^2+(mu a)^2*(dphi a)^2:=by
  rw [Fin.sum_univ_two]
  norm_num [planeJet]
  linear_combination ((dmu a)^2+(mu a)^2*(dphi a)^2)*cos_sq_add_sin_sq (phi a)
def delta(X mu:Charge):ℝ:=∑a:Fin 3,X a*mu a^2
def fiberMetric(L:ℝ)(X mu:Charge)(a:Fin 3):ℝ:=L^2*mu a^2/(sqrt (delta X mu)*X a)
def polarMetric(L:ℝ)(X mu:Charge)(a:Fin 3):ℝ:=L^2/(sqrt (delta X mu)*X a)
def covAngular(L:ℝ)(omega Aval:Charge):Charge:=fun a=>omega a+Aval a/L
theorem actual_weighted_tangent(L:ℝ)(X mu phi dmu omega Aval:Charge):
    (∑a:Fin 3,polarMetric L X mu a*(∑b:Fin 2,planeJet mu phi dmu (covAngular L omega Aval) a b^2))=
    ∑a:Fin 3,(polarMetric L X mu a*dmu a^2+fiberMetric L X mu a*(omega a+Aval a/L)^2):=by
  apply Finset.sum_congr rfl;intro a _
  rw [true_plane_norm]
  unfold polarMetric fiberMetric covAngular;ring
theorem local_gauge {L:ℝ}(lp:0<L)(omega Aval shift:Charge):
    covAngular L (fun a=>omega a-shift a) (fun a=>Aval a+L*shift a)=covAngular L omega Aval:=by
  funext a;unfold covAngular
  field_simp [lp.ne'];ring
theorem weights_positive {L:ℝ}{X mu:Charge}(lp:0<L)(xp:∀a,0<X a)(mp:∀a,mu a≠0)(a:Fin 3):
    0<fiberMetric L X mu a:=by
  have dp:0<delta X mu:=by
    unfold delta
    apply Finset.sum_pos (fun a _=>mul_pos (xp a) (sq_pos_of_ne_zero (mp a))) Finset.univ_nonempty
  unfold fiberMetric
  exact div_pos (mul_pos (sq_pos_of_pos lp) (sq_pos_of_ne_zero (mp a))) (mul_pos (sqrt_pos.mpr dp) (xp a))
def kinetic(d:ℝ)(L A omega:ℝ):ℝ:=d*(omega+A/L)^2/2
def momentum(d L A omega:ℝ):ℝ:=d*(omega+A/L)
def solveOmega(d L A p:ℝ):ℝ:=p/d-A/L
theorem genuine_angular_momentum(d L A omega:ℝ):
    HasDerivAt (kinetic d L A) (momentum d L A omega) omega:=by
  apply (((((hasDerivAt_id omega).add_const (A/L)).pow 2).const_mul d).div_const 2).congr_deriv
  unfold momentum;simp only [id_eq];ring
theorem actual_Routh {d:ℝ}(dp:0<d)(L A p:ℝ):
    (momentum d L A (solveOmega d L A p)=p) ∧
    (∀omega,kinetic d L A omega-p*omega=p*A/L-p^2/(2*d)+
        d*(omega-solveOmega d L A p)^2/2):=by
  constructor
  · unfold momentum solveOmega
    field_simp [dp.ne'];ring
  · intro omega
    unfold kinetic solveOmega
    field_simp [dp.ne'];ring
theorem reduced_R_charge {d:ℝ}(dp:0<d)(L A p:ℝ):
    kinetic d L A (solveOmega d L A p)-p*solveOmega d L A p=p*A/L-p^2/(2*d):=by
  rw [(actual_Routh dp L A p).2,sub_self,zero_pow (by decide),mul_zero,zero_div,add_zero]
theorem all_three_Routh {L:ℝ}{X mu:Charge}(lp:0<L)(xp:∀a,0<X a)(mp:∀a,mu a≠0)
    (A p:Charge):
    (∑a:Fin 3,(kinetic (fiberMetric L X mu a) L (A a) (solveOmega (fiberMetric L X mu a) L (A a) (p a))-
      p a*solveOmega (fiberMetric L X mu a) L (A a) (p a)))=
    ∑a:Fin 3,(p a*(A a/L)-p a^2/(2*fiberMetric L X mu a)):=by
  apply Finset.sum_congr rfl;intro a _
  rw [reduced_R_charge (weights_positive lp xp mp a)]
  ring
#print axioms actual_plane_jet
#print axioms true_sphere
#print axioms actual_weighted_tangent
#print axioms local_gauge
#print axioms all_three_Routh
end AdS5CFT4.Moduli.STU.KK
