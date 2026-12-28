import AdS5CFT4.Gauge.IIBKKTensorGLField
import AdS5CFT4.Gauge.IIBRoundPatch
/-! Selected physical l=1 S5 scalar harmonic at a genuine normal
graph chart. The embedding is (sqrt(1−|y|²),y), its first
Cartesian coordinate is a scalar harmonic, and the complete actual
normal-coordinate Hessian trace at the north pole gives −5/L².
This independently realizes the physical leading GL KK momentum,
without asserting existence of any black-hole static eigenmode. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear.GL
open Real Matrix Filter
open scoped Topology BigOperators
set_option maxRecDepth 2000
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBProduct (I M)
open AdS5CFT4.Moduli.IIB

def delta(a b:I):ℝ:=if a=b then 1 else 0
def graphY(y:Coord I):ℝ:=sqrt (2-RR.den y)
def graph(y:Coord I):ℝ×Coord I:=(graphY y,y)
def graphMetric (L:ℝ)(y:Coord I):M:=
  fun i j=>L^2*(delta i j+y i*y j/(2-RR.den y))

theorem graph_unit {y:Coord I}(h:RR.den y<2):
    (graph y).1^2+∑i:I,((graph y).2 i)^2=1:=by
  unfold graph graphY
  dsimp only
  rw [Real.sq_sqrt (sub_nonneg.mpr h.le)]
  unfold RR.den RR.δdot
  simp only [pow_two]
  ring

theorem graphY_jet {y:Coord I}(h:RR.den y<2)(a:I):
    HasDerivAt (fun t=>graphY (shift y a t)) (-y a/graphY y) 0:=by
  have D:HasDerivAt (fun t=>RR.den (shift y a t)) (2*y a) 0:=
    AdS5CFT4.Gauge.IIBProduct.Round.den_jet y a
  have J:=((hasDerivAt_const (0:ℝ) (2:ℝ)).fun_sub D).sqrt
    (show 2-RR.den (shift y a 0)≠0 by rw [shift0];exact (sub_pos.mpr h).ne')
  rw [shift0] at J
  unfold graphY
  apply J.congr_deriv
  field_simp [(sqrt_pos.mpr (sub_pos.mpr h)).ne']
  ring

theorem actual_graph_first {y:Coord I}(h:RR.den y<2)(a:I):scalarPart graphY y a= -y a/graphY y:=
  (graphY_jet h a).deriv

theorem actual_graph_metric {L:ℝ}{y:Coord I}(h:RR.den y<2)(i j:I):
    graphMetric L y i j=L^2*(delta i j+scalarPart graphY y i*scalarPart graphY y j):=by
  rw [actual_graph_first h i,actual_graph_first h j]
  unfold graphMetric graphY
  rw [show (-y i/sqrt (2-RR.den y))*(-y j/sqrt (2-RR.den y))=
    y i*y j/(2-RR.den y) by
      have P:=sqrt_pos.mpr (sub_pos.mpr h)
      field_simp [P.ne',(sub_pos.mpr h).ne']
      rw [Real.sq_sqrt (sub_nonneg.mpr h.le)] <;>ring]

theorem den_on_axis(a:I)(t:ℝ):RR.den (shift (0:Coord I) a t)=1+t^2:=by
  unfold RR.den RR.δdot shift
  simp [Pi.zero_apply,ite_mul,mul_ite,Finset.sum_ite_eq',pow_two,eq_comm]

theorem graphY_origin:graphY (0:Coord I)=1:=by norm_num [graphY,RR.den,RR.δdot]

theorem graphY_actual_hessian(a b:I):
    scalarSecond graphY (0:Coord I) a b= -delta a b:=by
  have H:∀ᶠ t:ℝ in 𝓝 0,RR.den (shift (0:Coord I) a t)<2:=by
    have C:ContinuousAt (fun t:ℝ=>1+t^2) 0:=continuousAt_const.add (continuous_id.pow 2).continuousAt
    have J:=C.eventually_lt continuousAt_const (by norm_num:1+(0:ℝ)^2<2)
    simpa only [den_on_axis] using J
  have K:(fun t=>scalarPart graphY (shift (0:Coord I) a t) b)=ᶠ[𝓝 0]
      (fun t:ℝ=>-(delta a b*t)/sqrt (1-t^2)):=by
    filter_upwards [H] with t ht
    rw [actual_graph_first ht]
    simp [graphY,den_on_axis,shift,Pi.zero_apply,delta,eq_comm]
    split_ifs <;>ring_nf <;>rfl
  unfold scalarSecond
  rw [K.deriv_eq]
  have F:HasDerivAt (fun t:ℝ=>sqrt (1-t^2)) 0 0:=by
    simpa [pow_two] using (((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub
      ((hasDerivAt_id' (0:ℝ)).fun_mul (hasDerivAt_id' (0:ℝ)))).sqrt (by norm_num))
  have J:=(((hasDerivAt_id' (0:ℝ)).const_mul (delta a b)).neg).fun_div F (by norm_num)
  simpa using J.deriv

theorem graph_metric_origin(L:ℝ):graphMetric L 0=(L^2:ℝ)•(1:M):=by
  ext i j
  simp [graphMetric,delta,Matrix.one_apply,Matrix.smul_apply]

theorem graph_metric_normal(L:ℝ):metricPart (graphMetric L) (0:Coord I)=0:=by
  funext a i j
  unfold metricPart
  have E:(fun t=>graphMetric L (shift (0:Coord I) a t) i j)=
      fun t:ℝ=>L^2*(delta i j+(if i=a then t else 0)*(if j=a then t else 0)/(1-t^2)):=by
    funext t;simp [graphMetric,den_on_axis,shift,Pi.zero_apply] <;>ring_nf <;>simp
  rw [E]
  by_cases hi:i=a <;>by_cases hj:j=a <;>simp [hi,hj]

theorem graph_metric_inverse {L:ℝ}(lp:0<L):
    (graphMetric L 0)⁻¹=(1/L^2:ℝ)•(1:M):=by
  rw [graph_metric_origin]
  apply Matrix.inv_eq_right_inv
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,lp.ne'] <;>field_simp [lp.ne']

theorem true_l1_angular_laplacian {L:ℝ}(lp:0<L):
    (∑a:I,∑b:I,(graphMetric L 0)⁻¹ a b*scalarSecond graphY 0 a b)=-(5/L^2):=by
  rw [graph_metric_inverse lp]
  simp_rw [graphY_actual_hessian]
  simp [Matrix.smul_apply,Matrix.one_apply,delta,Fin.sum_univ_succ]
  ring

#print axioms actual_graph_metric
#print axioms graphY_actual_hessian
#print axioms graph_metric_normal
#print axioms true_l1_angular_laplacian
end AdS5CFT4.Gauge.IIBLinear.GL
