import AdS5CFT4.Gauge.AxionScreenTrialPolynomial
import AdS5CFT4.Gauge.AxionScreenGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Genuine trial profile G=u⁴P(u²) in the physical AdS5 axion energy and
normalization. Both improper radial endpoint integrands become exact
polynomials; compute the actual Rayleigh quotient, not a fitted eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open Real Set MeasureTheory Filter
open scoped Interval Topology

def G(u:ℝ):ℝ:=u^4*P (u^2)
def DG(u:ℝ):ℝ:=u^3*H (u^2)
def J(u:ℝ):ℝ:=(1-u^4)*H (u^2)
def DJ(u:ℝ):ℝ:=2*u*(-2*u^2*H (u^2)+(1-u^4)*DH (u^2))

theorem G_jet(u:ℝ):HasDerivAt G (DG u) u:=by
  unfold G DG H
  convert (hasDerivAt_pow 4 u).mul ((P_jet (u^2)).comp u (hasDerivAt_pow 2 u)) using 1 <;>first | rfl | (simp only [Function.comp_apply];ring)

theorem G_positive {u:ℝ}(h:0<u)(h1:u≤1):0<G u:=by
  unfold G;exact mul_pos (pow_pos h _) (P_pos (sq_nonneg u) (by nlinarith [mul_nonneg h.le (sub_nonneg.mpr h1)]))

theorem J_exact {u:ℝ}(h:0<u):p u*DG u=J u:=by
  unfold J p DG;field_simp [h.ne']

theorem J_jet(u:ℝ):HasDerivAt J (DJ u) u:=by
  unfold J DJ
  convert ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 4 u)).mul ((H_jet (u^2)).comp u (hasDerivAt_pow 2 u)) using 1
  · rfl
  · simp only [Function.comp_apply,Pi.sub_apply];ring

theorem barrier_radial {u:ℝ}(h:0<u)(h1:u<1):0≤ -DJ u-(23/2)*w u*G u:=by
  have A:0≤barrier (u^2):=barrier_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg h.le (sub_nonneg.mpr h1.le)])
  have E: -DJ u-(23/2)*w u*G u=u*barrier (u^2):=by
    unfold DJ w G barrier;field_simp [h.ne'] <;>ring
  rw [E];positivity

def numPoly(u:ℝ):ℝ:=u^3*(1-u^4)*(H (u^2))^2
def denPoly(u:ℝ):ℝ:=u^5*(P (u^2))^2

theorem energy_exact {u:ℝ}(h:0<u):p u*(DG u)^2=numPoly u:=by
  unfold p DG numPoly;field_simp [h.ne'] <;>ring

theorem norm_exact {u:ℝ}(h:0<u):w u*(G u)^2=denPoly u:=by
  unfold w G denPoly;field_simp [h.ne'] <;>ring

def coeffNum:Fin 11→ℝ:=![16,-1152/25,39656/625,-155724/3125,70629/15625,129831/3125,
  -3656079/62500,292023/6250,-380979/15625,47763/6250,-68121/62500]
def coeffDen:Fin 9→ℝ:=![1,-48/25,5919/2500,-13251/6250,1399449/1000000,-174069/250000,
  129879/500000,-15921/250000,7569/1000000]

theorem num_expansion(u:ℝ):numPoly u=∑i:Fin 11,coeffNum i*u^(2*i.val+3):=by
  norm_num [numPoly,H,P,DP,coeffNum,Fin.sum_univ_succ];ring

theorem den_expansion(u:ℝ):denPoly u=∑i:Fin 9,coeffDen i*u^(2*i.val+5):=by
  norm_num [denPoly,P,coeffDen,Fin.sum_univ_succ];ring

theorem integral_poly {n:ℕ}(c:Fin n→ℝ)(e:Fin n→ℕ):
    (∫u in (0:ℝ)..1,∑i:Fin n,c i*u^(e i))=∑i:Fin n,c i/((e i:ℝ)+1):=by
  let F:=fun u:ℝ=>∑i:Fin n,(c i/((e i:ℝ)+1))*u^(e i+1)
  have D(u:ℝ):HasDerivAt F (∑i:Fin n,c i*u^(e i)) u:=by
    unfold F
    apply HasDerivAt.fun_sum
    intro i hi
    convert (hasDerivAt_pow (e i+1) u).const_mul (c i/((e i:ℝ)+1)) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp [show (e i:ℝ)+1≠0 by positivity] <;>ring
  have C:Continuous (fun u:ℝ=>∑i:Fin n,c i*u^(e i)):=by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>D u) (C.intervalIntegrable ..)]
  simp [F]

theorem measured_num:(∫u in (0:ℝ)..1,numPoly u)=244393067/385000000:=by
  simp_rw [num_expansion]
  rw [integral_poly]
  norm_num [coeffNum,Fin.sum_univ_succ]

theorem measured_den:(∫u in (0:ℝ)..1,denPoly u)=253087781/4620000000:=by
  simp_rw [den_expansion]
  rw [integral_poly]
  norm_num [coeffDen,Fin.sum_univ_succ]

theorem trial_rayleigh:
    ((∫u in Ioo (0:ℝ) 1,p u*(DG u)^2)/(∫u in Ioo (0:ℝ) 1,w u*(G u)^2))=2932716804/253087781:=by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu=>energy_exact hu.1),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu=>norm_exact hu.1)]
  rw [←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    measured_num,measured_den]
  norm_num
#print axioms barrier_radial
#print axioms measured_num
#print axioms measured_den
#print axioms trial_rayleigh
end AdS5CFT4.Gauge.AxionScreen
