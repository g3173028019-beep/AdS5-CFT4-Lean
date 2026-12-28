import AdS5CFT4.Moduli.SchwingerDiskGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Actual H3 Fermi chart around the semicircular cap at finite
radial cutoff. Starting from the Poincare metric, the real
coordinate change is differentiated in both independent variables.
The cap is η=0; a general normal graph is η(u,θ). -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerFree
open Real

def D(e u:ℝ):ℝ:=cosh e*cosh u-sinh e
def B(e u:ℝ):ℝ:=cosh e*sinh u
def X(e u:ℝ):ℝ:=sinh e*cosh u-cosh e
def z (rho e u:ℝ):ℝ:=rho/D e u
def r (rho e u:ℝ):ℝ:=rho*B e u/D e u

theorem positive_D(e u:ℝ):0<D e u:=by
  have h:0<cosh e:=cosh_pos e
  have E:0<cosh e-sinh e:=by rw [Real.cosh_sub_sinh];positivity
  unfold D
  nlinarith only [E,mul_nonneg h.le (sub_nonneg.mpr (one_le_cosh u))]

theorem D_eta(e u:ℝ):HasDerivAt (fun t=>D t u) (X e u) e:=
  ((hasDerivAt_cosh e).mul_const (cosh u)).sub (hasDerivAt_sinh e)

theorem D_rad(e u:ℝ):HasDerivAt (D e) (B e u) u:=
  ((hasDerivAt_cosh u).const_mul (cosh e)).sub_const (sinh e)

theorem B_eta(e u:ℝ):HasDerivAt (fun t=>B t u) (sinh e*sinh u) e:=
  (hasDerivAt_cosh e).mul_const (sinh u)

theorem B_rad(e u:ℝ):HasDerivAt (B e) (cosh e*cosh u) u:=
  (hasDerivAt_sinh u).const_mul (cosh e)

theorem z_eta(rho e u:ℝ):
    HasDerivAt (fun t=>z rho t u) (-rho*X e u/(D e u)^2) e:=by
  unfold z
  convert (hasDerivAt_const e rho).div (D_eta e u) (positive_D e u).ne' using 1 <;>ring

theorem z_rad(rho e u:ℝ):
    HasDerivAt (z rho e) (-rho*B e u/(D e u)^2) u:=by
  unfold z
  convert (hasDerivAt_const u rho).div (D_rad e u) (positive_D e u).ne' using 1 <;>ring

lemma difference_squares(e u:ℝ):D e u^2-X e u^2=(sinh u)^2:=by
  calc
    _=(cosh e^2-sinh e^2)*(cosh u^2-1):=by unfold D X;ring
    _=_:=by rw [cosh_sq_sub_sinh_sq e,one_mul];linarith [cosh_sq_sub_sinh_sq u]

lemma B_eta_numer(e u:ℝ):
    sinh e*sinh u*D e u-B e u*X e u=sinh u:=by
  unfold D B X
  linear_combination sinh u*cosh_sq_sub_sinh_sq e

lemma B_rad_numer(e u:ℝ):
    cosh e*cosh u*D e u-B e u*B e u= -cosh e*X e u:=by
  unfold D B X
  linear_combination (cosh e)^2*cosh_sq_sub_sinh_sq u

theorem r_eta(rho e u:ℝ):
    HasDerivAt (fun t=>r rho t u) (rho*sinh u/(D e u)^2) e:=by
  have H:=((B_eta e u).const_mul rho).div (D_eta e u) (positive_D e u).ne'
  apply H.congr_deriv
  rw [←mul_assoc]
  calc
    _=rho*(sinh e*sinh u*D e u-B e u*X e u)/(D e u)^2:=by ring
    _=_:=by rw [B_eta_numer]

theorem r_rad(rho e u:ℝ):
    HasDerivAt (r rho e) (-rho*cosh e*X e u/(D e u)^2) u:=by
  have H:=((B_rad e u).const_mul rho).div (D_rad e u) (positive_D e u).ne'
  apply H.congr_deriv
  calc
    _=rho*(cosh e*cosh u*D e u-B e u*B e u)/(D e u)^2:=by ring
    _=_:=by rw [B_rad_numer];ring

-- Literal Poincare polar metric pullback by the measured jets.
def metricRead (L rho e u:ℝ)(a b c:ℝ):ℝ:=
  L^2/(z rho e u)^2*((a*deriv (fun t=>z rho t u) e+b*deriv (z rho e) u)^2+
    (a*deriv (fun t=>r rho t u) e+b*deriv (r rho e) u)^2+
    (r rho e u)^2*c^2)

theorem actual_fermi_metric {rho:ℝ}(rp:0<rho)(L e u a b c:ℝ):
    metricRead L rho e u a b c=L^2*(a^2+(cosh e)^2*b^2+(B e u)^2*c^2):=by
  rw [metricRead,(z_eta rho e u).deriv,(z_rad rho e u).deriv,
    (r_eta rho e u).deriv,(r_rad rho e u).deriv]
  unfold z r
  field_simp [rp.ne',(positive_D e u).ne']
  have K:=difference_squares e u
  unfold B
  linear_combination -L^2*(a^2+b^2*cosh e^2)*K

#print axioms actual_fermi_metric
end AdS5CFT4.Moduli.SchwingerFree
