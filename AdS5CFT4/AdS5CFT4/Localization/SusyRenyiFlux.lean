import AdS5CFT4.Localization.SusyRenyiBolt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Charged hyperbolic STU metric and actual conserved electric flux
Work at any point in a unit orthonormal H³ frame, so the local
determinant contains the warp factors but not the arbitrary H³
coordinate Jacobian. Euclidean amplitude μ is paired with the
imaginary Lorentzian charge/potential; their i² supplies minus
sign in the physical first law. Evaluate the literal radial
derivative of the charge potential and the scalar-weighted flux.
-/
open Real Filter Set Matrix
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SusyRenyiFlux
open SusyRenyiHyperbolic SusyRenyiBolt

def metric(L:ℝ)(w:Weights)(q r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal ![-f L w q r/(h L w q r)^2,h L w q r/f L w q r,
    h L w q r*r^2,h L w q r*r^2,h L w q r*r^2]
def invMetric(L:ℝ)(w:Weights)(q r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
  diagonal ![-(h L w q r)^2/f L w q r,f L w q r/h L w q r,
    1/(h L w q r*r^2),1/(h L w q r*r^2),1/(h L w q r*r^2)]
theorem actual_inverse{L q r:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(R:rh L w q<r):
    metric L w q r*invMetric L w q r=1:=by
  have H:=h_pos L w q r
  have F:=actual_exterior L0 Q w R
  have R0:0<r:=(rh_pos L0 Q w).trans R
  unfold metric invMetric
  rw [diagonal_mul_diagonal,←diagonal_one]
  congr 1
  funext i;fin_cases i <;>simp <;>field_simp [F.ne',H.ne',R0.ne']
theorem actual_det{L q r:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(R:rh L w q<r):
    (metric L w q r).det= -(h L w q r)^2*r^6:=by
  unfold metric
  rw [det_diagonal]
  simp [Fin.prod_univ_five]
  have H:=h_pos L w q r
  have F:=actual_exterior L0 Q w R
  field_simp [F.ne',H.ne'] <;>ring
theorem measured_density{L q r:ℝ}(L0:0<L)(Q:0<q)(w:Weights)(R:rh L w q<r):
    sqrt (-(metric L w q r).det)=h L w q r*r^3:=by
  rw [actual_det L0 Q w R,show -(-(h L w q r)^2*r^6)=(h L w q r)^2*r^6 by ring]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity [h_pos L w q r,(rh_pos L0 Q w).trans R])).mpr
  ring

def scalar(L:ℝ)(w:Weights)(q u r:ℝ):ℝ:=h L w q r/harm L w q u r
def euclidA(L:ℝ)(w:Weights)(q u r:ℝ):ℝ:=1/harm L w q u r-x q u

theorem harm_jet{r:ℝ}(R:0<r)(L q u:ℝ)(w:Weights):
    HasDerivAt (harm L w q u) (-2*charge L w q u/r^3) r:=by
  unfold harm
  apply (((hasDerivAt_const r (charge L w q u)).div (hasDerivAt_pow 2 r) (pow_ne_zero _ R.ne')).const_add 1).congr_deriv
  field_simp [R.ne'] <;>ring
theorem actual_A_jet{L q u r:ℝ}(L0:0<L)(Q:0<q)(U:0<x q u)(w:Weights)(R:rh L w q≤r):
    HasDerivAt (euclidA L w q u) (2*charge L w q u/(r^3*(harm L w q u r)^2)) r:=by
  have R0:0<r:=(rh_pos L0 Q w).trans_le R
  have H:=harm_pos L0 Q U w R
  unfold euclidA
  apply (((hasDerivAt_const r (1:ℝ)).div (harm_jet R0 L q u w) H.ne').sub_const _).congr_deriv
  field_simp [H.ne',R0.ne'] <;>ring
theorem A_bolt{L q u:ℝ}(L0:0<L)(Q:0<q)(U:0<x q u)(w:Weights):
    euclidA L w q u (rh L w q)=0:=by
  unfold euclidA;rw [horizon_harm L0 Q U.ne'];simp
theorem A_boundary(L q u:ℝ)(w:Weights):Tendsto (euclidA L w q u) atTop (𝓝 (1-x q u)):=by
  have I:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have H:Tendsto (harm L w q u) atTop (𝓝 1):=by
    convert (((I.pow 2).const_mul (charge L w q u)).const_add 1) using 1
    · funext r;unfold harm;rw [inv_pow];ring
    · ring
  convert ((tendsto_const_nhds (x:=(1:ℝ))).div H one_ne_zero).sub_const (x q u) using 1
  · funext r;unfold euclidA;simp only [Pi.div_apply,one_div]
  · norm_num

def radialFlux(L:ℝ)(w:Weights)(q u r:ℝ):ℝ:=
  -sqrt (-(metric L w q r).det)/(scalar L w q u r)^2*
    invMetric L w q r 1 1*invMetric L w q r 0 0*deriv (euclidA L w q u) r
theorem actual_flux{L q u r:ℝ}(L0:0<L)(Q:0<q)(U:0<x q u)(w:Weights)(R:rh L w q<r):
    radialFlux L w q u r=2*charge L w q u:=by
  have H:=h_pos L w q r
  have F:=actual_exterior L0 Q w R
  have P:=harm_pos L0 Q U w R.le
  have R0:0<r:=(rh_pos L0 Q w).trans R
  unfold radialFlux scalar invMetric
  rw [measured_density L0 Q w R,(actual_A_jet L0 Q U w R.le).deriv]
  simp
  field_simp [H.ne',F.ne',P.ne',R0.ne'] <;>ring

def areaMetric(L:ℝ)(w:Weights)(q:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  diagonal (fun _ ↦h L w q (rh L w q)*(rh L w q)^2)
theorem horizon_area{L q:ℝ}(L0:0<L)(Q:0<q)(w:Weights):
    sqrt (areaMetric L w q).det=L^3*X w q:=by
  have H:=h_pos L w q (rh L w q)
  have R:=rh_pos L0 Q w
  have A:=radius_density L0 Q w
  unfold areaMetric
  rw [det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have B:0≤(h L w q (rh L w q)*(rh L w q)^2)^3:=by positivity
  have E:sqrt ((h L w q (rh L w q)*(rh L w q)^2)^3)=
      (rh L w q)^3*(h L w q (rh L w q)*sqrt (h L w q (rh L w q))) :=by
    apply (sqrt_eq_iff_eq_sq B (by positivity)).mpr
    simp only [mul_pow,sq_sqrt H.le];ring
  rw [E,show (rh L w q)^3=(rh L w q)^2*rh L w q by ring,mul_assoc,A,rh_sq Q];ring

#print axioms actual_inverse
#print axioms measured_density
#print axioms actual_flux
#print axioms horizon_area
end AdS5CFT4.Localization.SusyRenyiFlux
