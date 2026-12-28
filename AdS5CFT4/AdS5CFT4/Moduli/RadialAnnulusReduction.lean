import AdS5CFT4.Moduli.RadialAnnulusVariation
/-! Actual reduction of order with a strictly positive reference
solution. Its reciprocal square is integrated on finite intervals,
so no Bessel K pole or asymptotic existence axiom is required. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real MeasureTheory Set
open scoped Interval Topology

structure PositiveSolution(nu q:ℝ) extends Solution nu q where
  pos:∀s,0<val s

def reductionIntegrand {nu q:ℝ}(F:PositiveSolution nu q)(s:ℝ):ℝ:=1/(F.val s)^2
def reductionPrimitive {nu q:ℝ}(F:PositiveSolution nu q)(a s:ℝ):ℝ:=∫t in a..s,reductionIntegrand F t

theorem reduction_integrand_cont {nu q:ℝ}(F:PositiveSolution nu q):Continuous (reductionIntegrand F):=
  continuous_const.div (F.toSolution.toProfile.cont.pow 2) (fun s=>by change (F.val s)^2≠0; exact pow_ne_zero _ (F.pos s).ne')

theorem true_primitive_jet {nu q:ℝ}(F:PositiveSolution nu q)(a s:ℝ):
    HasDerivAt (reductionPrimitive F a) (reductionIntegrand F s) s:=by
  let C:=reduction_integrand_cont F
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable a s)
      C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

def secondaryV {nu q:ℝ}(F:PositiveSolution nu q)(a s:ℝ):ℝ:=F.val s*reductionPrimitive F a s
def secondaryD {nu q:ℝ}(F:PositiveSolution nu q)(a s:ℝ):ℝ:=F.d s*reductionPrimitive F a s+1/F.val s

theorem secondary_jet {nu q:ℝ}(F:PositiveSolution nu q)(a s:ℝ):
    HasDerivAt (secondaryV F a) (secondaryD F a s) s:=by
  apply ((F.jet s).fun_mul (true_primitive_jet F a s)).congr_deriv
  unfold secondaryD reductionIntegrand
  field_simp [(F.pos s).ne'] <;>ring

theorem secondary_second_jet {nu q:ℝ}(F:PositiveSolution nu q)(a s:ℝ):
    HasDerivAt (secondaryD F a) (potential nu q s*secondaryV F a s) s:=by
  have A:=(F.second s).fun_mul (true_primitive_jet F a s)
  have B:=(hasDerivAt_const s (1:ℝ)).fun_div (F.jet s) (F.pos s).ne'
  apply (A.fun_add B).congr_deriv
  unfold secondaryV reductionIntegrand
  field_simp [(F.pos s).ne'] <;>ring

def secondarySolution {nu q:ℝ}(F:PositiveSolution nu q)(a:ℝ):Solution nu q where
  val:=secondaryV F a
  d:=secondaryD F a
  jet:=secondary_jet F a
  dc:=continuous_iff_continuousAt.mpr (fun s=>(secondary_second_jet F a s).continuousAt)
  second:=secondary_second_jet F a

theorem secondary_left_value {nu q:ℝ}(F:PositiveSolution nu q)(a:ℝ):
    secondaryV F a a=0 ∧ secondaryD F a a=1/F.val a:=by
  simp [secondaryV,secondaryD,reductionPrimitive]

theorem actual_primitive_positive {nu q a b:ℝ}(F:PositiveSolution nu q)(ab:a<b):
    0<reductionPrimitive F a b:=by
  unfold reductionPrimitive
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((reduction_integrand_cont F).intervalIntegrable _ _) _ ab
  intro s _
  unfold reductionIntegrand
  have:=F.pos s
  positivity

theorem secondary_right_positive {nu q a b:ℝ}(F:PositiveSolution nu q)(ab:a<b):
    0<secondaryV F a b:=mul_pos (F.pos b) (actual_primitive_positive F ab)

theorem actual_unit_wronskian {nu q:ℝ}(F:PositiveSolution nu q)(a s:ℝ):
    F.val s*secondaryD F a s-F.d s*secondaryV F a s=1:=by
  unfold secondaryD secondaryV
  field_simp [(F.pos s).ne'] <;>ring

def linearSolutions {nu q:ℝ}(F W:Solution nu q)(A B:ℝ):Solution nu q where
  val:=fun s=>A*F.val s+B*W.val s
  d:=fun s=>A*F.d s+B*W.d s
  jet:=fun s=>((F.jet s).const_mul A).fun_add ((W.jet s).const_mul B)
  dc:=(F.dc.const_mul A).add (W.dc.const_mul B)
  second:=fun s=>by
    apply (((F.second s).const_mul A).fun_add ((W.second s).const_mul B)).congr_deriv
    ring

def interpolate {nu q:ℝ}(F:PositiveSolution nu q)(a b A B:ℝ):Solution nu q:=
  linearSolutions F.toSolution (secondarySolution F a) (A/F.val a)
    ((B-A*F.val b/F.val a)/secondaryV F a b)

theorem true_interpolating_endpoints {nu q a b:ℝ}(F:PositiveSolution nu q)(ab:a<b)(A B:ℝ):
    (interpolate F a b A B).val a=A ∧ (interpolate F a b A B).val b=B:=by
  have wp:=secondary_right_positive F ab
  constructor
  · change A/F.val a*F.val a+_ * secondaryV F a a=A
    rw [(secondary_left_value F a).1,mul_zero,add_zero]
    field_simp [(F.pos a).ne']
  · change A/F.val a*F.val b+((B-A*F.val b/F.val a)/secondaryV F a b)*secondaryV F a b=B
    field_simp [(F.pos a).ne',wp.ne'] <;>ring

theorem true_interpolating_minimum {nu q a b:ℝ}(F:PositiveSolution nu q)(qp:0≤q)(ab:a<b)(A B:ℝ)
    (W:Profile)(wa:W.val a=A)(wb:W.val b=B):
    subtractedAction nu q a b (interpolate F a b A B).toProfile≤subtractedAction nu q a b W:=by
  obtain ⟨ha,hb⟩:=true_interpolating_endpoints F ab A B
  exact actual_minimum qp ab.le (interpolate F a b A B) W (wa.trans ha.symm) (wb.trans hb.symm)

#print axioms true_primitive_jet
#print axioms secondary_second_jet
#print axioms actual_unit_wronskian
#print axioms true_interpolating_endpoints
#print axioms true_interpolating_minimum
end AdS5CFT4.Moduli.RadialAnnulus
