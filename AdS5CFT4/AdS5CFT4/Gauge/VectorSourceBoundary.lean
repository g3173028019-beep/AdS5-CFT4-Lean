import AdS5CFT4.Gauge.VectorSourceEvans

/-! Lifting the sourced resolvent back to the genuine, unsubtracted vector
Einstein equation and its asymptotic electric source/current coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open Set Filter VectorShear MeasureTheory
open ShearVolterra (Seg q_one)
open scoped Topology Interval

theorem qReg_point (q : ℝ) (W : S) (x : Seg) : qReg q W x=q+(Q W x-1) := by
  change q*1+(Q W x-1)=_;ring

private theorem regular (l p q j : ℝ) (good : inverseGood l p) (hk : q*hA l p+j*hB l p=0) (x : Seg) :
    let W := slope l p q j
    (1-(x:ℝ)^4)*W x=l*qReg q W x+(x:ℝ)*A (force l p q j W) x := by
  let W := slope l p q j; let Y := force l p q j W
  have fx := congrArg (fun Z : S=>Z x) (slope_equation good q j).symm
  change (-R 0 (l•W) x+coeff x*A Y x-R 3 Y x)/ShearVolterra.q x=W x at fx
  rw [div_eq_iff (zero_lt_one.trans_le (q_one x)).ne',scalar_R0] at fx
  have sm := cut_mass Y x
  have h := (mass_match l p q j).trans hk
  change l*q+M 3 Y=0 at h
  rw [sm] at h
  dsimp only; rw [qReg_point]
  change (1-(x:ℝ)^4)*W x=l*(q+(1-(1-(x:ℝ))*R 0 W x-1))+(x:ℝ)*A Y x
  unfold ShearVolterra.q coeff at fx
  linear_combination -(1-(x:ℝ))*fx-h

def totalQ (l p q j x : ℝ) := q-1+charge (slope l p q j) x+j*jet l p x
def totalS (l p q j x : ℝ) := -primitive (force l p q j (slope l p q j)) x+j*sourceS l p x

theorem UV_source (l p q j : ℝ) : Tendsto (totalS l p q j) (𝓝[>] 0) (𝓝 j) := by
  have c := (primitiveD (force l p q j (slope l p q j)) 0).continuousAt.continuousWithinAt (s:=Ioi 0)
  change Tendsto (fun x:ℝ=> -primitive (force l p q j (slope l p q j)) x+j*sourceS l p x) _ _
  simpa [primitive] using c.tendsto.neg.add ((sourceS_UV l p).const_mul j)

theorem finite_part_charge (l p q j : ℝ) :
    Tendsto (fun x=>totalQ l p q j x-j*jet l p x) (𝓝[>] 0) (𝓝 (q*outA l p+j*outB l p)) := by
  have c := (charge_deriv (slope l p q j) 0).continuousAt.continuousWithinAt (s:=Ioi 0)
  have e : q*outA l p+j*outB l p=q-1+charge (slope l p q j) 0 := by
    rw [←out_match,qReg_point,Q_integral];unfold charge;change q+((1-∫t in (0:ℝ)..1,extn (slope l p q j) t)-1)=_;ring
  rw [e];change Tendsto (fun x=>(q-1+charge (slope l p q j) x+j*jet l p x)-j*jet l p x) _ _
  simpa only [add_sub_cancel_right] using c.tendsto.const_add (q-1)

/-- Original radial equation with physical source j; the singular jet's
inhomogeneity cancels at every positive radius, including at the EF horizon. -/
theorem sourced_equation {l p : ℝ} (good : inverseGood l p) {q j : ℝ} (matchUV : q*hA l p+j*hB l p=0)
    (x : Seg) (pos : 0<(x:ℝ)) :
    totalS l p q j x=(x:ℝ)^3*(l*totalQ l p q j x-(1-(x:ℝ)^4)*deriv (totalQ l p q j) x) ∧
    deriv (totalS l p q j) (x:ℝ)= -(x:ℝ)^3*(l*deriv (totalQ l p q j) x+p*totalQ l p q j x) := by
  let W := slope l p q j;let Y:=force l p q j W
  have d : HasDerivAt (totalQ l p q j) (W x+j*jetD l p x) x := by
    have f := ((charge_deriv W (x:ℝ)).const_add (q-1)).add ((jet_first l p pos).const_mul j)
    rw [extn_at] at f;exact f
  have ds := ((primitiveD Y x).neg).add ((actual_jet_equation l p pos).const_mul j)
  change HasDerivAt (totalS l p q j) _ (x:ℝ) at ds
  rw [extn_at] at ds
  change HasDerivAt _ (-((x:ℝ)^3*Y x)+j*((x:ℝ)^3*(remainder l p x-l*jetD l p x-p*jet l p x))) (x:ℝ) at ds
  have re := regular l p q j good matchUV x
  change (1-(x:ℝ)^4)*W x=l*qReg q W x+(x:ℝ)*A Y x at re
  have cq : qReg q W x=q-1+charge W x := by
    rw [qReg_point,Q_integral]; unfold charge;ring
  rw [cq] at re
  have fy : Y x=l*W x+p*(q-1+charge W x)+j*remainder l p x := by
    change l*W x+p*qReg q W x+j*remainder l p x=_;rw [cq]
  rw [d.deriv,ds.deriv,fy]
  constructor
  · change -(primitive Y x)+j*sourceS l p x=_
    rw [show primitive Y x=(x:ℝ)^4*A Y x from (left_frame Y x).symm]
    unfold sourceS totalQ; change _=(x:ℝ)^3*(l*(q-1+charge W x+j*jet l p x)-(1-(x:ℝ)^4)*(W x+j*jetD l p x))
    linear_combination (x:ℝ)^3*re
  · change _ = -(x:ℝ)^3*(l*(W x+j*jetD l p x)+p*(q-1+charge W x+j*jet l p x));ring

#print axioms sourced_equation
#print axioms finite_part_charge
end AdS5CFT4.Gauge.VectorSource
