import AdS5CFT4.Gauge.HotShearMode

/-! # Returning from the contraction to the original Einstein momentum

The Volterra fixed point is not simply labelled a solution. The actual
affine change of variables y=x+(1−x)t yields the integrated field equation,
which we differentiate on 0<x<1. The momentum has a continuous horizon
value without imposing outgoing data. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearVolterra
open Real Set Filter MeasureTheory
open scoped Topology BigOperators Interval

def g (s : ℂ) (t : ℝ) := liftSlope s t/(t:ℂ)^3
def P (s : ℂ) (x : ℝ) := 1+∫ t in x..1, g s t

private theorem g_m (s : ℂ) : Measurable (g s) := (slope_cont s).measurable.div
  (Complex.continuous_ofReal.measurable.pow_const 3)
private theorem g_c (s : ℂ) {x : ℝ} (hx : 0<x) : ContinuousAt (g s) x :=
  (slope_cont s).continuousAt.div (Complex.continuous_ofReal.pow 3).continuousAt
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'))
private theorem g_int (s : ℂ) {x : ℝ} (hx : 0<x) (hx1 : x≤1) : IntervalIntegrable (g s) volume x 1 := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le hx1] at ht; exact (g_c s (hx.trans_le ht.1)).continuousWithinAt

theorem momentum_deriv (s : ℂ) {x : ℝ} (hx : 0<x) (hx1 : x≤1) :
    HasDerivAt (P s) (-(g s x)) x := by
  have d := intervalIntegral.integral_hasDerivAt_left (g_int s hx hx1)
    (g_m s).stronglyMeasurable.stronglyMeasurableAtFilter (g_c s hx)
  exact d.const_add 1
theorem momentum_horizon (s : ℂ) : P s 1=1 := by simp [P]

private theorem frame (s : ℂ) (x : Seg) (hx : 0<(x:ℝ)) :
    (((1-x:ℝ):ℂ))*integralOp (slope s) x =
      (∫ t in (x:ℝ)..1, liftSlope s t) + ((x:ℝ):ℂ)^3*∫ t in (x:ℝ)..1, g s t := by
  let J := fun t : ℝ => liftSlope s t+((x:ℝ):ℂ)^3*g s t
  have eq (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      integrand (slope s) x t = J ((x:ℝ)+(1-x)*t) := by
    rw [uIcc_of_le zero_le_one] at ht
    have yval : y x t=(x:ℝ)+(1-x)*t := by simp [y,clip,projIcc_of_mem zero_le_one ht]
    have hy := (sample x t).property
    have cp : clip (y x t) = sample x t := by
      exact projIcc_of_mem zero_le_one (show y x t ∈ Icc (0:ℝ) 1 from hy)
    rw [←yval]; simp only [J,g,liftSlope,cp,integrand,wgt,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_pow,Complex.ofReal_div]
    ring
  have linear := intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) J (1-(x:ℝ)) (x:ℝ)
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel] at linear
  rw [integralOp,intervalIntegral.integral_congr eq,←Complex.real_smul,linear]
  exact intervalIntegral.integral_add ((slope_cont s).intervalIntegrable _ _)
    ((g_int s hx x.property.2).const_mul _) |>.trans (by rw [intervalIntegral.integral_const_mul])

/-- Einstein momentum constitutive relation, without dividing by frequency:
(1−x⁴) fₓ = s[f−x³P]. This is sufficient to recover the original divergence
equation upon differentiation, with correct orientation x=H/r. -/
theorem momentum_relation {s : ℂ} (small : ‖s‖<1/4) {x : ℝ} (hx : 0<x) (hx1 : x≤1) :
    (1-(x:ℂ)^4)*liftSlope s x = s*(profile s x - (x:ℂ)^3*P s x) := by
  let u : Seg := ⟨x,hx.le,hx1⟩
  have fixed := congrArg (fun a : Space => a u) (slope_fixed small)
  change s*((seed u:ℂ)-integralOp (slope s) u/(q u:ℂ))=slope s u at fixed
  have fr := frame s u hx
  have clipu : clip x=u := by exact projIcc_of_mem zero_le_one u.property
  have nq : (q u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (q_one u)).ne'
  rw [liftSlope,clipu,←fixed,seed,Complex.ofReal_div]
  simp only [profile,P]
  simp only [Complex.ofReal_sub,Complex.ofReal_one] at fr
  unfold q at *; dsimp only [u,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow] at *
  field_simp [nq]
  push_cast
  linear_combination -s*(1+x+(x:ℂ)^2+(x:ℂ)^3)*fr

#print axioms momentum_relation
end AdS5CFT4.Gauge.ShearVolterra
