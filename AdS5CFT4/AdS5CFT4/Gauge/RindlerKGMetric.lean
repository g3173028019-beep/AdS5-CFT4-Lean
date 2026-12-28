import AdS5CFT4.Gauge.RindlerBoost
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Original diagonal Lorentz metric of the actual AdS boost wedge,
in (t,r,s,y,z), with inverse and volume. This is the derived wedge,
not an imported planar black-brane tensor equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Matrix Complex
abbrev Idx:=Fin 5
def metricDiag(L r s:ℝ):Idx→ℝ:=
  ![-lapse L r,(lapse L r)⁻¹,r^2,r^2*(Real.exp s)^2,r^2*(Real.exp s)^2]
def inverseDiag(L r s:ℝ):Idx→ℝ:=
  ![-(lapse L r)⁻¹,lapse L r,(r^2)⁻¹,(r^2*(Real.exp s)^2)⁻¹,(r^2*(Real.exp s)^2)⁻¹]
def metric(L r s:ℝ):Matrix Idx Idx ℝ:=Matrix.diagonal (metricDiag L r s)
def inverse(L r s:ℝ):Matrix Idx Idx ℝ:=Matrix.diagonal (inverseDiag L r s)
theorem lapse_pos {L r:ℝ}(lp:0<L)(rp:L<r):0<lapse L r:=div_pos (radicand_pos lp rp) (sq_pos_of_pos lp)
theorem true_metric_quad(L r s a b c d e:ℝ):
    (∑i:Idx,∑j:Idx,(![a,b,c,d,e]:Idx→ℝ) i*metric L r s i j*(![a,b,c,d,e]:Idx→ℝ) j)=
      -(lapse L r)*a^2+b^2/lapse L r+r^2*(c^2+(Real.exp s)^2*(d^2+e^2)):=by
  norm_num [Fin.sum_univ_succ,metric,metricDiag,Matrix.diagonal_apply,div_eq_mul_inv]
  ring
theorem actual_inverse {L r:ℝ}(lp:0<L)(rp:L<r)(s:ℝ):metric L r s*inverse L r s=1:=by
  rw [metric,inverse,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [metricDiag,inverseDiag,Matrix.one_apply,Matrix.diagonal_apply,
    (lapse_pos lp rp).ne',(lp.trans rp).ne',(Real.exp_pos s).ne'] <;>field_simp [(lp.trans rp).ne',(Real.exp_pos s).ne']
theorem determinant {L r:ℝ}(lp:0<L)(rp:L<r)(s:ℝ):
    (metric L r s).det= -(r^6*(Real.exp s)^4):=by
  rw [metric,Matrix.det_diagonal]
  norm_num [metricDiag,Fin.prod_univ_succ,(lapse_pos lp rp).ne']
  ring
def volumeDensity(r s:ℝ):ℝ:=r^3*(Real.exp s)^2
theorem true_volume {L r:ℝ}(lp:0<L)(rp:L<r)(s:ℝ):
    Real.sqrt (-(metric L r s).det)=volumeDensity r s:=by
  rw [determinant lp rp,neg_neg,show r^6*(Real.exp s)^4=(r^3*(Real.exp s)^2)^2 by ring,
    Real.sqrt_sq (by have:=lp.trans rp;positivity)]
  rfl
def originalFlux(L r s:ℝ)(jet:Idx→ℂ)(i:Idx):ℂ:=
  (Real.sqrt (-(metric L r s).det):ℂ)*(∑j:Idx,(inverse L r s i j:ℂ)*jet j)
theorem flux_original {L r:ℝ}(lp:0<L)(rp:L<r)(s:ℝ)(jet:Idx→ℂ)(i:Idx):
    originalFlux L r s jet i=(volumeDensity r s:ℂ)*(inverseDiag L r s i:ℂ)*jet i:=by
  unfold originalFlux
  rw [true_volume lp rp]
  simp [inverse,Matrix.diagonal_apply,apply_ite,Finset.sum_ite_eq',mul_assoc]
#print axioms actual_inverse
#print axioms true_volume
#print axioms flux_original
end AdS5CFT4.Gauge.Rindler
