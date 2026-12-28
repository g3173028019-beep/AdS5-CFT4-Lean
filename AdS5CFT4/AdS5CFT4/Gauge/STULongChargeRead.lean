import AdS5CFT4.Gauge.STUHelicalExteriorPhysical
import AdS5CFT4.Gauge.STULongDualField
/-! Actual physical electric background in the dual longitudinal
description. Base g3=R⁴ g_(v,r,z), its determinant factor is R⁷ c.
With the chosen orientation (v,r,z), dual axion slope is
minus the independently measured physical electric Gauss charge.
The other orientation reverses all three axions. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Matrix Finset AdS5CFT4.Moduli.STU
open scoped BigOperators
def baseVolume(R c:ℝ):ℝ:=R^7*c
def baseRaisedVR(R c E:ℝ):ℝ:= E/(R^8*c^2)
def electricDensity(R c Z E:ℝ):ℝ:=baseVolume R c*(R^4*Z)*baseRaisedVR R c E
theorem physical_density{R c Z E:ℝ}(hp:0<R)(hc:0<c):
    electricDensity R c Z E=R^3*Z*(E/c):=by
  unfold electricDensity baseVolume baseRaisedVR
  field_simp [hp.ne',hc.ne'] <;>ring
def efBase(R c f:ℝ):Matrix N N ℝ:=
  !![-R^4*f,R^4*c,0;R^4*c,0,0;0,0,R^6]
def efInv(R c f:ℝ):Matrix N N ℝ:=
  !![0,1/(R^4*c),0;1/(R^4*c),f/(R^4*c^2),0;0,0,1/R^6]
theorem ef_inverse{R c:ℝ}(rp:0<R)(cp:0<c)(f:ℝ):efBase R c f*efInv R c f=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [efBase,efInv,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_three] <;>
    field_simp [rp.ne',cp.ne'] <;>ring
theorem ef_det(R c f:ℝ):Matrix.det (efBase R c f)= -R^14*c^2:=by
  norm_num [efBase,Matrix.det_fin_three];ring
theorem actual_base_volume{R c:ℝ}(rp:0<R)(cp:0<c)(f:ℝ):
    Real.sqrt (-Matrix.det (efBase R c f))=baseVolume R c:=by
  rw [ef_det];unfold baseVolume
  rw [show -(-R^14*c^2)=(R^7*c)^2 by ring,Real.sqrt_sq (by positivity)]
def raisedVR(R c f E:ℝ):ℝ:=∑i:N,∑j:N,efInv R c f 0 i*efInv R c f 1 j*F (-E) 0 0 i j
theorem actual_raisedVR{R c:ℝ}(rp:0<R)(cp:0<c)(f E:ℝ):
    raisedVR R c f E=baseRaisedVR R c E:=by
  norm_num [raisedVR,efInv,F,baseRaisedVR,Fin.sum_univ_three]
  field_simp [rp.ne',cp.ne'] <;>ring
theorem actual_electric_density{R c:ℝ}(rp:0<R)(cp:0<c)(f Z E:ℝ):
    Real.sqrt (-Matrix.det (efBase R c f))*(R^4*Z)*raisedVR R c f E=
      electricDensity R c Z E:=by rw [actual_base_volume rp cp,actual_raisedVR rp cp];rfl
-- E is F_rv, not F_vr, so the dual slope in orientation v,r,z is −E-charge.
theorem actual_STU_slope(Q:Charge)(h u:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈STUHelicalExterior.ex)(i:N):
    electricDensity (rootP Q (h/u)) (cEF Q (h/u)) (STUDC.gaugeWeight Q (h/u) i)
      (ED Q (horizonM Q h) 1 (h/u) i) = STUHelicalExterior.charge Q h i:=by
  let D:=STUHelicalExterior.physicalData Q h u hp qp temp hu
  have H:=D.charge i
  change electricDensity D.R D.c (D.Z i) (ED Q (horizonM Q h) 1 (h/u) i)=D.Q i
  rw [physical_density D.Rpos D.cpos]
  exact H.symm
theorem actual_axion_background(Q:Charge)(h u:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hu:u∈STUHelicalExterior.ex)(i:N)(v r z:ℝ):
    HasDerivAt (fun z:ℝ=> -STUHelicalExterior.charge Q h i*z)
      (-electricDensity (rootP Q (h/u)) (cEF Q (h/u)) (STUDC.gaugeWeight Q (h/u) i)
        (ED Q (horizonM Q h) 1 (h/u) i)) z:=by
  rw [actual_STU_slope Q h u hp qp temp hu i]
  exact ((hasDerivAt_id' z).const_mul (-STUHelicalExterior.charge Q h i)).congr_deriv (by ring)
#print axioms actual_electric_density
#print axioms actual_STU_slope
#print axioms actual_axion_background
end AdS5CFT4.Gauge.STULongDual
