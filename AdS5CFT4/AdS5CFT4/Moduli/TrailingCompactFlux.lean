import AdS5CFT4.Moduli.TrailingExterior
/-! Normalized radial current for the all-radius action, by change of variables
in the actual horizon-to-UV integral, not a membrane constitutive assumption. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Volterra
open AdS5CFT4.Gauge.ShearVolterra Real Set Filter MeasureTheory
open scoped Topology BigOperators Interval
variable (d : Fin 5)
def g (s : ℂ) (t : ℝ) := liftSlope d s t/(t:ℂ)^d.val
def P (s : ℂ) (x : ℝ) := 1+∫ t in x..1, g d s t

private theorem g_m (s : ℂ) : Measurable (g d s) := (slope_cont d s).measurable.div
  (Complex.continuous_ofReal.measurable.pow_const d.val)
private theorem g_c (s : ℂ) {x : ℝ} (hx : 0<x) : ContinuousAt (g d s) x :=
  (slope_cont d s).continuousAt.div (Complex.continuous_ofReal.pow d.val).continuousAt
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'))
private theorem g_int (s : ℂ) {x : ℝ} (hx : 0<x) (hx1 : x≤1) : IntervalIntegrable (g d s) volume x 1 := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le hx1] at ht; exact (g_c d s (hx.trans_le ht.1)).continuousWithinAt

theorem momentum_deriv (s : ℂ) {x : ℝ} (hx : 0<x) (hx1 : x≤1) :
    HasDerivAt (P d s) (-(g d s x)) x := by
  have d := intervalIntegral.integral_hasDerivAt_left (g_int d s hx hx1)
    (g_m d s).stronglyMeasurable.stronglyMeasurableAtFilter (g_c d s hx)
  exact d.const_add 1
theorem momentum_horizon (s : ℂ) : P d s 1=1 := by simp [P]

private theorem frame (s : ℂ) (x : Seg) (hx : 0<(x:ℝ)) :
    (((1-x:ℝ):ℂ))*wintegralOp d.val (slope d s) x =
      (∫ t in (x:ℝ)..1, liftSlope d s t) + ((x:ℝ):ℂ)^d.val*∫ t in (x:ℝ)..1, g d s t := by
  let J := fun t : ℝ => liftSlope d s t+((x:ℝ):ℂ)^d.val*g d s t
  have eq (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      wintegrand d.val (slope d s) x t = J ((x:ℝ)+(1-x)*t) := by
    rw [uIcc_of_le zero_le_one] at ht
    have yval : y x t=(x:ℝ)+(1-x)*t := by simp [y,clip,projIcc_of_mem zero_le_one ht]
    have hy := (sample x t).property
    have cp : clip (y x t) = sample x t := by
      exact projIcc_of_mem zero_le_one (show y x t ∈ Icc (0:ℝ) 1 from hy)
    rw [←yval]; simp only [J,g,liftSlope,cp,wintegrand,wwgt,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_pow,Complex.ofReal_div]
    rw [div_pow];ring
  have linear := intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) J (1-(x:ℝ)) (x:ℝ)
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel] at linear
  rw [wintegralOp,intervalIntegral.integral_congr eq,←Complex.real_smul,linear]
  exact intervalIntegral.integral_add ((slope_cont d s).intervalIntegrable _ _)
    ((g_int d s hx x.property.2).const_mul _) |>.trans (by rw [intervalIntegral.integral_const_mul])


theorem geom_identity (n:ℕ)(z:ℝ): (1-z)*geom n z=1-z^n :=by
  induction n with
  | zero => simp [geom]
  | succ n ih => unfold geom; rw [Finset.sum_range_succ,pow_succ]; unfold geom at ih;linear_combination ih
theorem momentum_relation {s:ℂ}(small:‖s‖<1/4){x:ℝ}(hx:0<x)(hx1:x≤1):
    (1-(x:ℂ)^4)*liftSlope d s x=s*(profile d s x-(x:ℂ)^d.val*P d s x):=by
  let u : Seg := ⟨x,hx.le,hx1⟩
  have fixed:=congrArg (fun a:Space=>a u) (slope_fixed d small)
  change s*(((geom d.val x/q u:ℝ):ℂ)-wintegralOp d.val (slope d s) u/(q u:ℂ))=slope d s u at fixed
  have fr:=frame d s u hx
  have clipu : clip x=u:=projIcc_of_mem zero_le_one u.property
  have nq : (q u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (q_one u)).ne'
  have G : (1-(x:ℂ))*(geom d.val x:ℂ)=1-(x:ℂ)^d.val:=by exact_mod_cast geom_identity d.val x
  have factor : (1-(x:ℂ))*(q u:ℂ)=1-(x:ℂ)^4:=by dsimp [q,u];push_cast;ring
  rw [liftSlope,clipu,←fixed,←factor,Complex.ofReal_div]
  simp only [profile,P]; simp only [Complex.ofReal_sub,Complex.ofReal_one] at fr
  change (1-(x:ℂ))*wintegralOp d.val (slope d s) u = _ at fr
  field_simp [nq]
  linear_combination s*(G-fr)
#print axioms momentum_relation
end AdS5CFT4.Moduli.Trailing.Volterra
