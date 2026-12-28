import AdS5CFT4.Protected.BFGreenChordal
import AdS4CFT3.DistantDiskFLMBulkExchange
/-! Genuine AdS5 BF Δ=2 propagator for the leading FLM scalar
exchange between distant hemispheres. The existing normalized
six-dimensional Newton angular integral gives the true 5d
closed propagator. Only dimension-independent modular and
depth-cancellation mathematics is reused from the old 4/3
project, not its different physical conformal scalar action
or propagators. Unit AdS radius; the scalar normalization
cancels out of the physical exchange. -/
noncomputable section
namespace AdS5CFT4.Gauge.BFMutual
open Real Filter Set MeasureTheory
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.Witten.BFExchange
open AdS4CFT3.DistantDiskFLM
open scoped Topology

def c:ℝ:=1/(2*π^2)
def dressing(y:ℝ):ℝ:=1/((1-y)*sqrt (1-y))
lemma dressing_UV:ContinuousAt dressing 0 ∧ dressing 0=1:=by
  have H:Continuous (fun y:ℝ=>(1-y)*sqrt (1-y)):=by fun_prop
  constructor
  · apply continuousAt_const.div H.continuousAt
    norm_num
  · norm_num [dressing]

/-- Literal 4d Euclidean displacement in a chosen direction. -/
def axis(D:ℝ):E4:=WithLp.toLp 2 (fun i:Fin 4=>if i=0 then D else 0)
lemma axis_distance_sq(D:ℝ):dist (axis D) (0:E4)^2=D^2:=by
  rw [dist_zero_right,EuclideanSpace.norm_sq_eq]
  simp [axis,Fin.sum_univ_four,Real.norm_eq_abs,sq_abs]
lemma axis_distance {D:ℝ}(hD:0<D):dist (axis D) (0:E4)=D:=by
  have E:=axis_distance_sq D
  nlinarith [dist_nonneg (x:=axis D) (y:=(0:E4))]
lemma axis_nonzero {D:ℝ}(hD:0<D):axis D≠0:=by
  intro h
  have E:=axis_distance hD
  rw [h,dist_self] at E
  linarith

def physical(z Z x:ℝ):ℝ:=green z 0 Z (axis x⁻¹)
theorem exact_physical_green {z Z x:ℝ}(hz:0<z)(hZ:0<Z)(hx:0<x):
    physical z Z x=propagator 2 c z Z dressing x:=by
  have dx:0<x⁻¹:=inv_pos.mpr hx
  let D:=BFExchange.E z Z 0 (axis x⁻¹)
  have De:D=Z^2+z^2+x⁻¹^2:=by
    unfold D BFExchange.E
    rw [axis_distance_sq]
  have dp:0<D:=by rw [De];positivity
  have gap:0<D-2*Z*z:=by
    rw [De];nlinarith [sq_nonneg (Z-z),sq_pos_of_pos dx]
  have H:halfChord z Z x=z*Z/D:=by
    unfold halfChord chordCore
    rw [De]
    field_simp [hx.ne',show 1+(z^2+Z^2)*x^2≠0 by positivity,show Z^2+z^2+x⁻¹^2≠0 by positivity]
    ring
  have beta:0<1-(2*halfChord z Z x)^2:=by
    have J:0<2*halfChord z Z x:=by rw [H];positivity
    have K:2*halfChord z Z x<1:=by rw [H,←mul_div_assoc];apply (div_lt_one dp).mpr; nlinarith
    nlinarith
  have F:discriminant z Z 0 (axis x⁻¹)=D^2*(1-(2*halfChord z Z x)^2):=by
    unfold discriminant B
    change D^2-(2*Z*z)^2=_
    rw [H]
    field_simp [dp.ne'] <;>ring
  rw [physical,green_closed hz hZ (Or.inr (axis_nonzero dx).symm),F,sqrt_mul (sq_nonneg D),sqrt_sq dp.le]
  unfold propagator dressing c
  rw [Real.rpow_two,H]
  -- Green measure, rather than a presumed coefficient, supplies c.
  change (z*Z)^2*D/(2*π^2*(D^2*(1-(2*(z*Z/D))^2))*(D*sqrt (1-(2*(z*Z/D))^2)))=_
  rw [H] at beta
  field_simp [dp.ne',beta.ne',(sqrt_pos.mpr beta).ne',pi_ne_zero] <;>ring
#print axioms exact_physical_green
end AdS5CFT4.Gauge.BFMutual
