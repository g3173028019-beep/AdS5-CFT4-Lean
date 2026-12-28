import AdS5CFT4.Moduli.RadialAnnulusGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Exact real radial coordinate and field redefinition. No
assumed near-boundary series. For m²L²≥−4 the genuinely
subtracted quadratic form has nonnegative potential in log z,
including BF saturation. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real Set MeasureTheory
open scoped Topology Interval

structure Profile where
  val:ℝ→ℝ
  d:ℝ→ℝ
  jet:∀s,HasDerivAt val (d s) s
  dc:Continuous d

theorem Profile.cont(V:Profile):Continuous V.val:=
  continuous_iff_continuousAt.mpr (fun s=>(V.jet s).continuousAt)

def originalField(V:Profile)(z:ℝ):ℝ:=z^2*V.val (log z)
def originalGrad(V:Profile)(z:ℝ):ℝ:=z*(2*V.val (log z)+V.d (log z))

theorem original_field_jet(V:Profile){z:ℝ}(zp:0<z):
    HasDerivAt (originalField V) (originalGrad V z) z:=by
  have H:=((hasDerivAt_id' z).pow 2).fun_mul ((V.jet (log z)).comp z (Real.hasDerivAt_log zp.ne'))
  convert H using 1
  · rfl
  · simp [originalGrad]
    field_simp [zp.ne'] <;>ring

def potential (nu q s:ℝ):ℝ:=nu^2+q*exp (2*s)
def flatDensity (nu q:ℝ)(V:Profile)(s:ℝ):ℝ:=V.d s^2+potential nu q s*V.val s^2
def subtractedAction (nu q a b:ℝ)(V:Profile):ℝ:=∫s in a..b,flatDensity nu q V s

theorem true_density_transform {L m2 nu:ℝ}(Lp:0<L)(massRelation:nu^2=4+m2*L^2)
    (q s:ℝ)(V:Profile):
    radialDensity L m2 q (exp s) (originalField V (exp s)) (originalGrad V (exp s))*exp s=
      L^3/2*(flatDensity nu q V s+4*V.val s*V.d s):=by
  unfold radialDensity originalField originalGrad flatDensity potential
  rw [Real.log_exp,show exp (2*s)=(exp s)^2 by rw [pow_two,←Real.exp_add];congr 1;ring]
  rw [massRelation]
  field_simp [Real.exp_ne_zero] <;>ring

theorem radialDensity_continuousAt {L m2 q z:ℝ}(zp:0<z)(V:Profile):
    ContinuousAt (fun r=>radialDensity L m2 q r (originalField V r) (originalGrad V r)) z:=by
  have cl:ContinuousAt log z:=(Real.hasDerivAt_log zp.ne').continuousAt
  have cv:=V.cont.continuousAt.comp cl
  have cd:=V.dc.continuousAt.comp cl
  have cf:ContinuousAt (originalField V) z:=(original_field_jet V zp).continuousAt
  have cg:ContinuousAt (originalGrad V) z:=by
    unfold originalGrad
    exact continuousAt_id.mul ((cv.const_mul _).add cd)
  unfold radialDensity
  exact ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3))
    (by positivity: (2*z^3:ℝ)≠0)).mul
    ((cg.pow 2).add ((continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2)
      (by positivity: z^2≠0))).mul (cf.pow 2))))

theorem actual_radial_change (L m2 q a b:ℝ)(V:Profile):
    (∫z in exp a..exp b,radialDensity L m2 q z (originalField V z) (originalGrad V z))=
      ∫s in a..b,radialDensity L m2 q (exp s) (originalField V (exp s)) (originalGrad V (exp s))*exp s:=by
  let g:=fun z=>radialDensity L m2 q z (originalField V z) (originalGrad V z)
  have C:ContinuousOn g (exp '' uIcc a b):=by
    rintro z ⟨s,hs,rfl⟩
    exact (radialDensity_continuousAt (exp_pos s) V).continuousWithinAt
  exact (intervalIntegral.integral_comp_mul_deriv' (g:=g)
    (fun s _=>hasDerivAt_exp s) continuous_exp.continuousOn C).symm

theorem actual_boundary_cross (a b:ℝ)(V:Profile):
    (∫s in a..b,4*V.val s*V.d s)=2*(V.val b^2-V.val a^2):=by
  have H(s:ℝ):HasDerivAt (fun x=>2*V.val x^2) (4*V.val s*V.d s) s:=by
    convert ((V.jet s).pow 2).const_mul 2 using 1
    ring
  have C:Continuous (fun s=>4*V.val s*V.d s):=(V.cont.const_mul _).mul V.dc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>H s) (C.intervalIntegrable _ _)]
  ring

theorem true_subtracted_action {L m2 nu:ℝ}(Lp:0<L)(massRelation:nu^2=4+m2*L^2)
    (q a b:ℝ)(V:Profile):
    (∫z in exp a..exp b,radialDensity L m2 q z (originalField V z) (originalGrad V z))-
      L^3*(V.val b^2-V.val a^2)=L^3/2*subtractedAction nu q a b V:=by
  rw [actual_radial_change]
  simp_rw [true_density_transform Lp massRelation]
  have A:Continuous (flatDensity nu q V):=by
    unfold flatDensity potential
    exact (V.dc.pow 2).add ((continuous_const.add ((continuous_exp.comp
      (continuous_id.const_mul _)).const_mul _)).mul (V.cont.pow 2))
  have B:Continuous (fun s=>4*V.val s*V.d s):=(V.cont.const_mul _).mul V.dc
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),
    actual_boundary_cross]
  unfold subtractedAction
  ring

theorem subtracted_nonnegative {q a b:ℝ}(qp:0≤q)(ab:a≤b)(nu:ℝ)(V:Profile):
    0≤subtractedAction nu q a b V:=by
  unfold subtractedAction
  apply intervalIntegral.integral_nonneg ab
  intro s _
  unfold flatDensity potential
  positivity

#print axioms original_field_jet
#print axioms true_subtracted_action
#print axioms subtracted_nonnegative
end AdS5CFT4.Moduli.RadialAnnulus
