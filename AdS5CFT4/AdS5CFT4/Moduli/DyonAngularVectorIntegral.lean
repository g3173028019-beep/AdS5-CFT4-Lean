import AdS5CFT4.Moduli.DyonAngularTransverse
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
/-! Genuine vector-valued Maxwell field angular momentum. The
orientation is from charge 1 at the origin towards charge 2 on
the positive z axis; DSZ sign follows from x×(E×B). -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonAngular
open Real MeasureTheory

def commonC(e1 e2 g1 g2 d:ℝ):ℝ:=d*(e1*g2-e2*g1)/(4*π)^2

theorem angular_component(e1 e2 g1 g2 d:ℝ)(x:V)(i:I):
    angularDensity e1 e2 g1 g2 d x i=commonC e1 e2 g1 g2 d *
      (if i=2 then pair d x else -crossMoment d i x):=by
  rw [actual_angular_density,pair_readout]
  fin_cases i <;> simp [commonC,physicalPairFactor,crossMoment,PiLp.smul_apply,smul_eq_mul] <;> ring

theorem angular_component_L1(e1 e2 g1 g2:ℝ){d:ℝ}(dp:0<d)(i:I):
    Integrable (fun x:V=>angularDensity e1 e2 g1 g2 d x i):=by
  simp_rw [angular_component]
  by_cases h:i=2
  · simp only [h,ite_true]
    exact (pair_L1 dp).const_mul (commonC e1 e2 g1 g2 d)
  · simp only [if_neg h]
    have H:Integrable (fun x:V=> -crossMoment d i x):=(transverse_L1 dp i h).neg
    exact H.const_mul (commonC e1 e2 g1 g2 d)

theorem actual_angular_L1(e1 e2 g1 g2:ℝ){d:ℝ}(dp:0<d):
    Integrable (angularDensity e1 e2 g1 g2 d):=
  Integrable.of_eval_piLp (angular_component_L1 e1 e2 g1 g2 dp)

theorem angular_component_integral(e1 e2 g1 g2:ℝ){d:ℝ}(dp:0<d)(i:I):
    (∫x:V,angularDensity e1 e2 g1 g2 d x i)=
      if i=2 then (e1*g2-e2*g1)/(4*π) else 0:=by
  simp_rw [angular_component]
  by_cases h:i=2
  · simp only [h,if_true,integral_const_mul,pair_integral dp]
    unfold commonC
    field_simp [dp.ne',pi_ne_zero]
    <;> ring
  · simp [h,integral_const_mul,integral_neg,transverse_integral d i h]

theorem actual_measured_angular_momentum(e1 e2 g1 g2:ℝ){d:ℝ}(dp:0<d):
    (∫x:V,angularDensity e1 e2 g1 g2 d x)=axis ((e1*g2-e2*g1)/(4*π)):=by
  ext i
  change (∫x:V,angularDensity e1 e2 g1 g2 d x).ofLp i=_
  rw [eval_integral_piLp (angular_component_L1 e1 e2 g1 g2 dp),angular_component_integral e1 e2 g1 g2 dp]
  fin_cases i <;> simp [axis]

#print axioms actual_angular_L1
#print axioms actual_measured_angular_momentum
end AdS5CFT4.Moduli.DyonAngular
