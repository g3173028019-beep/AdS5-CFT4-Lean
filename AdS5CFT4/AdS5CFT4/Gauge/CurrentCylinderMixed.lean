import AdS5CFT4.Gauge.CurrentCylinderDictionary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! The independent mixed current tensor and Ward bridge, with
the angular component at x and radial time component at y.
For the reflected charge convention ρ=−JτJτ(Euclidean),
its positive-time identity is ∂sρ=div_{S³} M. The normalized
bulk charge uses a common inward flux orientation; its physical
gradient spatial flux is −iω/λ times the charge. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder
open Real Filter Set Finset
open scoped Topology BigOperators ComplexConjugate

def tangent(θ:ℝ):V:=![-sin θ,cos θ,0,0]
def flatMixed(C r θ:ℝ):ℝ:=
    C*r^3*(∑i,∑j,tangent θ i*inversion r θ i j*e0 j)/
      dot (separation r θ) (separation r θ)^3
def mixed(C s θ:ℝ):ℝ:=
    -C*sinh s*sin θ/(8*(D (cosh s) θ)^4)
def densityC(C c θ:ℝ):ℝ:=
    C*(4-3*c*cos θ-cos θ^2)/(8*(D c θ)^5)

theorem actual_mixed_contraction(r θ:ℝ)(h:r^2+1-2*r*cos θ≠0):
    (∑i,∑j,tangent θ i*inversion r θ i j*e0 j)=
      -(r^2-1)*sin θ/(r^2+1-2*r*cos θ):=by
  unfold inversion
  simp only [physical_sep]
  generalize hD:r^2+1-2*r*cos θ=W at h ⊢
  norm_num [Fin.sum_univ_four,tangent,e0,separation,direction]
  field_simp [h]
  rw [←hD]
  ring
theorem physical_mixed {s:ℝ}(sp:0<s)(C θ:ℝ):
    flatMixed C (exp s) θ=mixed C s θ:=by
  obtain ⟨rp,rh,cp,H⟩:=actual_radial_time sp
  have ep:0<exp s:=exp_pos _
  have d:0<D (cosh s) θ:=D_pos cp θ
  have E:exp s^2+1-2*exp s*cos θ=2*exp s*D (cosh s) θ:=by
    rw [D,cosh_eq,exp_neg];field_simp [ep.ne'] <;>ring
  have V:exp s^2-1=2*exp s*sinh s:=by
    rw [sinh_eq,exp_neg];field_simp [ep.ne'] <;>ring
  have ne:exp s^2+1-2*exp s*cos θ≠0:=by rw [E];positivity
  unfold flatMixed mixed
  rw [actual_mixed_contraction _ _ ne,physical_sep,E,V]
  field_simp [ep.ne',d.ne'] <;>ring

theorem density_deriv_c {c:ℝ}(cp:1<c)(C θ:ℝ):
    HasDerivAt (fun t=>density C t θ) (densityC C c θ) c:=by
  have A:HasDerivAt (fun t=>D t θ) 1 c:=by
    convert (hasDerivAt_id c).sub_const (cos θ) using 1
    rfl
  have B:HasDerivAt (fun t=>C*(t*cos θ-1)) (C*cos θ) c:=by
    convert ((((hasDerivAt_id c).mul_const (cos θ)).sub_const 1).const_mul C) using 1
    all_goals simp [id_eq]
  have N:=B.div ((A.pow 4).const_mul 8) (mul_ne_zero (by norm_num) (pow_ne_zero _ (D_pos cp θ).ne'))
  convert N using 1
  · funext t;simp [density,Pi.pow_apply]
  · unfold densityC
    simp only [Pi.pow_apply]
    field_simp [(D_pos cp θ).ne']
    unfold D
    ring

theorem actual_density_time {s:ℝ}(sp:0<s)(C θ:ℝ):
    HasDerivAt (fun t=>density C (cosh t) θ) (sinh s*densityC C (cosh s) θ) s:=by
  obtain ⟨_,_,cp,_⟩:=actual_radial_time sp
  convert (density_deriv_c cp C θ).comp s (hasDerivAt_cosh s) using 1 <;> first | rfl | ring
theorem actual_mixed_flux {s:ℝ}(sp:0<s)(C θ:ℝ):
    HasDerivAt (fun t=>sin t^2*mixed C s t)
      (sin θ^2*sinh s*densityC C (cosh s) θ) θ:=by
  obtain ⟨_,_,cp,_⟩:=actual_radial_time sp
  have d:D (cosh s) θ≠0:=(D_pos cp θ).ne'
  have A:=(((hasDerivAt_sin θ).pow 3).const_mul (-C*sinh s)).div
    (((D_first (cosh s) θ).pow 4).const_mul 8) (mul_ne_zero (by norm_num) (pow_ne_zero _ d))
  convert A using 1
  · funext t;unfold mixed;simp only [Pi.pow_apply,Pi.div_apply];ring
  · simp only [Pi.pow_apply]
    unfold densityC
    field_simp [d]
    unfold D
    have E:=sin_sq_add_cos_sq θ
    linear_combination (-4*C*sin θ^2*(cosh s-cos θ)^3)*E

theorem actual_local_Ward {s θ:ℝ}(sp:0<s)(h:sin θ≠0)(C:ℝ):
    deriv (fun t=>density C (cosh t) θ) s=
      deriv (fun t=>sin t^2*mixed C s t) θ/sin θ^2:=by
  rw [(actual_density_time sp C θ).deriv,(actual_mixed_flux sp C θ).deriv]
  field_simp [h]

namespace Bulk
open AdS5CFT4.Gauge.GlobalMaxwell
open AdS5CFT4.Moduli.GlobalKG (temporal temporal_first)

/-- Original magnetic radial weight times F_{xa}, in the same
inward radial flux sign as the original electric charge. The
nonzero spatial harmonic derivative is a common factor. -/
def gradientFlux(L g2:ℝ)(l n:ℕ)(x t:ℝ):ℂ:=
  -(magneticRadial L x/g2:ℝ)*AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue.A_x L l n x t

theorem actual_bulk_gradient {L g2 x:ℝ}(lp:0<L)(gp:0<g2)(xp:0<x)
    (l n:ℕ)(hl:1≤l)(t:ℝ):
    gradientFlux L g2 l n x t=
      -Complex.I*(frequency true l n/angularEigen true l:ℝ)*
        AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue.momentum g2 l n x t:=by
  have hp:0<angularEigen true l:=by
    simp [angularEigen]
    have P:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
    positivity
  have m:0<magneticRadial L x:=by unfold magneticRadial;positivity
  unfold gradientFlux AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue.A_x
    AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue.momentum Ex
  push_cast
  have M:(magneticRadial L x:ℂ)≠0:=by exact_mod_cast m.ne'
  have P:(angularEigen true l:ℂ)≠0:=by exact_mod_cast hp.ne'
  have G:(g2:ℂ)≠0:=by exact_mod_cast gp.ne'
  field_simp [M,P,G] <;>ring

theorem actual_bulk_continuity {L g2 x:ℝ}(lp:0<L)(gp:0<g2)(xp:0<x)
    (l n:ℕ)(hl:1≤l)(t:ℝ):
    deriv (AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue.momentum g2 l n x) t-
      (angularEigen true l:ℂ)*gradientFlux L g2 l n x t=0:=by
  have hp:0<angularEigen true l:=by
    simp [angularEigen]
    have P:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
    positivity
  rw [actual_bulk_gradient lp gp xp l n hl t]
  unfold AdS5CFT4.Gauge.GlobalMaxwell.ChargeResidue.momentum
  rw [((temporal_first (frequency true l n) t).const_mul ((mode true l n x/g2:ℝ):ℂ)).deriv]
  push_cast
  have P:(angularEigen true l:ℂ)≠0:=by exact_mod_cast hp.ne'
  field_simp [P] <;>ring
end Bulk
#print axioms physical_mixed
#print axioms actual_local_Ward
#print axioms Bulk.actual_bulk_gradient
#print axioms Bulk.actual_bulk_continuity
end AdS5CFT4.Gauge.CurrentCylinder
