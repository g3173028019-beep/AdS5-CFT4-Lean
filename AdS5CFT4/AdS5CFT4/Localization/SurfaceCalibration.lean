import Mathlib
/-! # Equivariant surface D3: a finite-cutoff DBI--WZ calibration
The RR potential here is the Poincaré potential r/y⁴, not the potential
of a globally compact four-cycle.  We compare graphs with fixed ends
and a fixed unit internal winding; no all-worldvolume claim is made. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceCalibration
def DBI (r y p:ℝ):=sqrt ((1+p^2)*(r^2+y^2))/y^4
def WZ (r y:ℝ):=r/y^4
def lagr (r y p:ℝ):=DBI r y p-WZ r y
theorem pointwise {r y:ℝ} (R:0<r) (Y:0<y) (p:ℝ) :
    p/y^3≤lagr r y p ∧ (p/y^3=lagr r y p ↔r*p=y) := by
  let m:=sqrt ((1+p^2)*(r^2+y^2))
  have M : 0 ≤ m :=sqrt_nonneg _
  have M2:m^2=(1+p^2)*(r^2+y^2):=sq_sqrt (by positivity)
  have S:m^2-(r+p*y)^2=(r*p-y)^2:=by rw [M2];ring
  have L : r+p*y ≤ m :=by nlinarith [sq_nonneg (r*p-y)]
  have E:r+p*y=m ↔ r*p=y := by
    constructor
    · intro h;nlinarith [sq_nonneg (r*p-y)]
    · intro h;have p0:0<p:=pos_of_mul_pos_right (h ▸ Y) R.le
      nlinarith [sq_nonneg (r+p*y),mul_pos p0 Y]
  have E₁:lagr r y p=(m-r)/y^4:=by unfold lagr DBI WZ m;ring
  rw [E₁,show p/y^3=p*y/y^4 by field_simp [Y.ne']];have Y4:0<y^4:=by positivity
  rw [div_le_div_iff_of_pos_right Y4,div_left_inj' Y4.ne'];constructor
  · linarith
  · convert E using 1 <;>constructor <;>intro H <;>linarith
theorem finite {a b:ℝ} (A:0<a) (AB:a≤b) (y p:ℝ→ℝ)
    (Y:∀r∈Icc a b,0<y r) (D:∀r∈Icc a b,HasDerivAt y (p r) r) (P:ContinuousOn p (Icc a b)):
    1/(2*(y a)^2)-1/(2*(y b)^2) ≤ (∫r in a..b,lagr r (y r) (p r)) := by
  have CY:ContinuousOn y (Icc a b):=fun r hr ↦(D r hr).continuousAt.continuousWithinAt
  have CL:ContinuousOn (fun r ↦lagr r (y r) (p r)) (Icc a b):=by
    unfold lagr DBI WZ
    exact (((continuousOn_const.add (P.pow 2)).mul ((continuousOn_id.pow 2).add (CY.pow 2))).sqrt.div
      (CY.pow 4) (fun r hr ↦pow_ne_zero 4 (Y r hr).ne')).sub
      (continuousOn_id.div (CY.pow 4) (fun r hr ↦pow_ne_zero 4 (Y r hr).ne'))
  have Cd:ContinuousOn (fun r ↦p r/(y r)^3) (Icc a b):=P.div (CY.pow 3) (fun r hr ↦pow_ne_zero 3 (Y r hr).ne')
  have D' (r:ℝ) (hr:r∈uIcc a b):HasDerivAt (fun r ↦-(1/(2*(y r)^2))) (p r/(y r)^3) r := by
    rw [uIcc_of_le AB] at hr
    have yr := Y r hr
    convert ((hasDerivAt_const r (1:ℝ)).div (((D r hr).pow 2).const_mul 2) (by positivity : 2*y r^2≠0)).neg using 1
    simp only [Pi.pow_apply];field_simp [yr.ne'];ring
  rw [←show -(1/(2*(y b)^2))- -(1/(2*(y a)^2))=1/(2*(y a)^2)-1/(2*(y b)^2) by ring,
    ←intervalIntegral.integral_eq_sub_of_hasDerivAt D' (Cd.intervalIntegrable_of_Icc AB)]
  exact intervalIntegral.integral_mono_on AB (Cd.intervalIntegrable_of_Icc AB) (CL.intervalIntegrable_of_Icc AB)
    (fun r hr ↦(pointwise (A.trans_le hr.1) (Y r hr) _).1)
theorem linear_saturates {r k:ℝ} (R:0<r) (K:0<k):lagr r (r/k) (1/k)=(1/k)/(r/k)^3:=
  ((pointwise R (div_pos R K) (1/k)).2.mpr (by ring)).symm
#print axioms finite
#print axioms linear_saturates
end AdS5CFT4.Localization.SurfaceCalibration

