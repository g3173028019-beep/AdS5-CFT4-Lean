import AdS5CFT4.Protected.JanusDilatonProper
import AdS5CFT4.Protected.JanusDilatonMetric
/-! Original axion zero-slice-harmonic quadratic response on the
non-supersymmetric Einstein–dilaton Janus, not the BPS interface.
The unperturbed axion is constant, so its linearized equation
decouples. In the real regular chart x∈(−R,R), inherited lapse Lx
is dμ/dx, and the original metric from physical pullback is
Lx² dx² + e^{2A} ds²_AdS4. Derive actual determinant/inverse and
the positive radial weight in the IIB Einstein-frame axion action.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusAxion
open AdS5CFT4.Protected.DilatonJanus Real Set Matrix
open scoped BigOperators

def sliceScale(B:Branch)(x z:ℝ):ℝ:=exp (2*B.warp x)/z^2
def diagonalMetric(B:Branch)(x z:ℝ):Fin 5→ℝ:=
  Fin.cases ((B.lapse x)^2) (fun i:Fin 4=>AdS5CFT4.Moduli.RGWall.eta i*sliceScale B x z)
def chartMetric(B:Branch)(x z:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal (diagonalMetric B x z)
def chartInverse(B:Branch)(x z:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=diagonal (fun i=>(diagonalMetric B x z i)⁻¹)
theorem diag_nonzero(B:Branch){x z:ℝ}(h:x∈B.domain)(hz:0<z)(i:Fin 5):
    diagonalMetric B x z i≠0:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · simpa [diagonalMetric] using pow_ne_zero 2 (B.lapse_pos h).ne'
  · have Z:AdS5CFT4.Moduli.RGWall.eta j≠0:=by
      unfold AdS5CFT4.Moduli.RGWall.eta;split_ifs<;>norm_num
    exact mul_ne_zero Z (by unfold sliceScale;positivity)
theorem actual_inverse(B:Branch){x z:ℝ}(h:x∈B.domain)(hz:0<z):
    chartInverse B x z*chartMetric B x z=1:=by
  rw [chartInverse,chartMetric,diagonal_mul_diagonal]
  ext i j
  by_cases e:i=j
  · subst j;simp [diag_nonzero B h hz i]
  · simp [diagonal_apply_ne _ e,Matrix.one_apply_ne e]
theorem actual_det(B:Branch)(x z:ℝ):
    (chartMetric B x z).det= -(B.lapse x)^2*(sliceScale B x z)^4:=by
  rw [chartMetric,det_diagonal,Fin.prod_univ_succ]
  simp only [diagonalMetric,Fin.cases_zero,Fin.cases_succ]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have E:(∏i:Fin 4,AdS5CFT4.Moduli.RGWall.eta i)= -1:=by
    norm_num [Fin.prod_univ_succ,AdS5CFT4.Moduli.RGWall.eta]
  rw [E];ring
theorem actual_volume(B:Branch){x z:ℝ}(h:x∈B.domain)(hz:0<z):
    sqrt (-(chartMetric B x z).det)=B.lapse x*exp (4*B.warp x)/z^4:=by
  rw [actual_det,neg_mul,neg_neg]
  have q:0<sliceScale B x z:=by unfold sliceScale;positivity
  rw [show (B.lapse x)^2*(sliceScale B x z)^4=(B.lapse x*(sliceScale B x z)^2)^2 by ring,
    sqrt_sq (mul_nonneg (B.lapse_pos h).le (sq_nonneg _))]
  unfold sliceScale
  rw [div_pow,show exp (2*B.warp x)^2=exp (4*B.warp x) by rw [←exp_nat_mul];norm_num <;>ring]
  ring
def phi(B:Branch)(p0 x:ℝ):ℝ:=p0+B.scalar x
def weight(B:Branch)(p0 x:ℝ):ℝ:=exp (4*B.warp x+2*phi B p0 x)*B.rate x
def resistanceWeight(B:Branch)(p0 x:ℝ):ℝ:=
    B.y x/sqrt (B.Q x)*exp (-2*phi B p0 x)
theorem weight_pos(B:Branch)(p0:ℝ){x:ℝ}(hx:x∈B.domain):0<weight B p0 x:=
  mul_pos (exp_pos _) (B.rate_pos hx)
theorem actual_axion_weight(B:Branch)(p0:ℝ){x z:ℝ}(hx:x∈B.domain)(hz:0<z):
    z^4*sqrt (-(chartMetric B x z).det)*exp (2*phi B p0 x)*chartInverse B x z 0 0=
      weight B p0 x:=by
  rw [actual_volume B hx hz]
  unfold chartInverse diagonalMetric weight
  simp only [diagonal_apply_eq,Fin.cases_zero,inv_pow]
  rw [exp_add,←B.reciprocal_rate]
  field_simp [hz.ne',(B.lapse_pos hx).ne']
  <;>ring
theorem reciprocal_weight(B:Branch)(p0:ℝ){x:ℝ}(hx:x∈B.domain):
    (weight B p0 x)⁻¹=resistanceWeight B p0 x:=by
  have y:=B.interior_y hx
  have q:=B.positive_Q (B.inner_to_closed hx)
  have e:exp (-4*B.warp x)=(B.y x)^2:=by
    rw [show -4*B.warp x=2*(-2*B.warp x) by ring,
      show exp (2*(-2*B.warp x))=(exp (-2*B.warp x))^2 by rw [←exp_nat_mul];norm_num,B.exp_warp hx]
  unfold resistanceWeight weight Branch.rate
  have H:(exp (4*B.warp x+2*phi B p0 x))⁻¹=B.y x^2*exp (-2*phi B p0 x):=by
    rw [←exp_neg,show -(4*B.warp x+2*phi B p0 x)= -4*B.warp x+(-2*phi B p0 x) by ring,exp_add,e]
  rw [_root_.mul_inv_rev,H]
  field_simp [y.1.ne',(sqrt_pos.2 q.1).ne']
  <;>ring
theorem resistance_cont(B:Branch)(p0:ℝ){x:ℝ}(hx:x∈B.closedDomain):
    ContinuousAt (resistanceWeight B p0) x:=by
  have q:B.Q x>0:=(B.positive_Q hx).1
  unfold resistanceWeight phi
  exact (B.y_cont.continuousAt.div (continuous_sqrt.continuousAt.comp B.Q_cont.continuousAt)
    (sqrt_pos.2 q).ne').mul
    (Real.continuous_exp.continuousAt.comp (((B.scalar_jet hx).continuousAt.const_add p0).const_mul (-2)))
theorem resistance_pos(B:Branch)(p0:ℝ){x:ℝ}(hx:x∈B.domain):0<resistanceWeight B p0 x:=by
  rw [←reciprocal_weight B p0 hx];exact inv_pos.2 (weight_pos B p0 hx)
#print axioms actual_det
#print axioms actual_volume
#print axioms actual_axion_weight
#print axioms reciprocal_weight
end AdS5CFT4.Gauge.JanusAxion
