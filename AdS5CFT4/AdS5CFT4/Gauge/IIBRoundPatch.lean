import AdS5CFT4.Gauge.IIBUniversalEinstein
import AdS5CFT4.Moduli.D3FluxChart
/-! Actual round internal stereographic patch. The metric is tied to
Moduli's literal Cartesian embedding and Gram calculation. Fresh
coordinate derivatives, inverse, Christoffel and differentiated
Christoffel use the same operators as the arbitrary-product theorem,
so the physical round-sphere specialization has no unexplained
curvature premise. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.Round
open Matrix Real Filter Set
open scoped Topology BigOperators
set_option maxRecDepth 3000
open AdS5CFT4.Gauge.IIBProduct
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

def δ(i j:I):ℝ:=if i=j then 1 else 0
def w(L:ℝ)(y:X):ℝ:=(2*L/RR.den y)^2
def p(y:X)(i:I):ℝ:= -2*y i/RR.den y
def dp(y:X)(a i:I):ℝ:= -2*δ a i/RR.den y+4*y i*y a/(RR.den y)^2

theorem w_pos {L:ℝ}(lp:0<L)(y:X):0<w L y:=sq_pos_of_pos (div_pos (by positivity) (RR.den_pos y))

def metric(L:ℝ)(y:X):M:=w L y•(1:M)
theorem actual_round_metric(L:ℝ)(y:X):metric L y=RR.sphereChartGram L y:=by
  ext i j
  simp [metric,w,RR.sphereChartGram,RR.stereo_metric,RR.coord_orth,Matrix.one_apply]
  split_ifs <;>ring

theorem round_det {L:ℝ}(lp:0<L)(y:X):(metric L y).det≠0:=by
  simp [metric,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,(w_pos lp y).ne']

def patch (L:ℝ)(lp:0<L):Patch where
  g:=metric L
  U:=univ
  openU:=isOpen_univ
  nonsingular:=fun y _=>round_det lp y

theorem dot_axis(y:X)(a:I):RR.δdot y (RR.coordE a)=y a:=by
  simp [RR.δdot,RR.coordE,mul_ite,eq_comm]

theorem shift_jet(y:X)(a:I):HasDerivAt (shift y a) (RR.coordE a) 0:=by
  apply hasDerivAt_pi.mpr
  intro i
  unfold shift RR.coordE
  by_cases h:i=a
  · subst i;simpa using (hasDerivAt_id' (0:ℝ)).const_add (y a)
  · simpa [h,Ne.symm h] using hasDerivAt_const (0:ℝ) (y i)

theorem den_jet(y:X)(a:I):HasDerivAt (fun t=>RR.den (shift y a t)) (2*y a) 0:=by
  have H:=(RR.dot_derivative (shift_jet y a) (shift_jet y a)).const_add 1
  rw [shift_zero,RR.dot_symmetric (RR.coordE a),dot_axis] at H
  exact H.congr_deriv (by ring)

theorem w_jet {L:ℝ}(y:X)(a:I):HasDerivAt (fun t=>w L (shift y a t)) (2*w L y*p y a) 0:=by
  have D:=den_jet y a
  have H:=((hasDerivAt_const (0:ℝ) (2*L)).fun_div D (by simpa using (RR.den_pos y).ne'))
  have J:=H.fun_mul H
  rw [shift_zero] at J
  unfold w p
  have U:=J.congr_deriv (show _=2*(2*L/RR.den y)^2*(-2*y a/RR.den y) by field_simp [(RR.den_pos y).ne'];ring)
  simpa only [pow_two] using U

theorem actual_part {L:ℝ}(lp:0<L)(y:X)(a i j:I):
    part (patch L lp) y a i j=2*w L y*p y a*δ i j:=by
  have D:HasDerivAt (fun t=>metric L (shift y a t) i j) (2*w L y*p y a*δ i j) 0:=by
    unfold metric δ
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    exact (w_jet (L:=L) y a).mul_const _
  exact D.deriv

theorem actual_lower_round {L:ℝ}(lp:0<L)(y:X)(a i j:I):
    lower (patch L lp) y a i j=w L y*(p y i*δ a j+p y j*δ a i-p y a*δ i j):=by
  unfold lower
  rw [actual_part lp,actual_part lp,actual_part lp]
  ring

theorem inverse_round {L:ℝ}(lp:0<L)(y:X):
    (metric L y)⁻¹=(w L y)⁻¹•(1:M):=by
  apply Matrix.inv_eq_right_inv
  simp [metric,Matrix.smul_mul,Matrix.mul_smul,smul_smul,(w_pos lp y).ne']

def gamma(y:X)(k i j:I):ℝ:=p y i*δ k j+p y j*δ k i-p y k*δ i j

theorem actual_round_connection {L:ℝ}(lp:0<L)(y:X)(k i j:I):
    connection (patch L lp) y k i j=gamma y k i j:=by
  let C:M:=fun a q=>lower (patch L lp) y a i q
  change ((metric L y)⁻¹*C) k j=_
  rw [inverse_round lp,Matrix.smul_mul,one_mul]
  change (w L y)⁻¹*lower (patch L lp) y k i j=_
  rw [actual_lower_round lp,gamma]
  field_simp [(w_pos lp y).ne']

theorem p_jet(y:X)(a i:I):
    HasDerivAt (fun t=>p (shift y a t) i) (dp y a i) 0:=by
  have H:HasDerivAt (fun t=>-2*shift y a t i) (-2*δ a i) 0:=by
    have J:=(hasDerivAt_pi.mp (shift_jet y a) i).const_mul (-2)
    simpa [δ,RR.coordE] using J
  have J:=H.fun_div (den_jet y a) (by simpa using (RR.den_pos y).ne')
  rw [shift_zero] at J
  unfold p dp
  exact J.congr_deriv (by field_simp [(RR.den_pos y).ne'];ring)

theorem actual_round_connPart {L:ℝ}(lp:0<L)(y:X)(a k i j:I):
    connPart (patch L lp) y a k i j=
      dp y a i*δ k j+dp y a j*δ k i-dp y a k*δ i j:=by
  unfold connPart
  simp_rw [actual_round_connection lp]
  exact ((((p_jet y a i).mul_const (δ k j)).fun_add ((p_jet y a j).mul_const (δ k i))).fun_sub
    ((p_jet y a k).mul_const (δ i j))).deriv

#print axioms actual_round_metric
#print axioms actual_round_connection
#print axioms actual_round_connPart
end AdS5CFT4.Gauge.IIBProduct.Round
