import AdS5CFT4.Perturbative.GKPLameEuclideanProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Actual nonzero real Euclidean waves of the physical transverse Lamé
operator on the entire line. In the below-ground window e≤0, the
invariant gives an explicit logarithmic derivative and exact Wronskian,
with no functional-determinant or theta-function spectral ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set MeasureTheory
open scoped Topology Interval

def euIntegral(p:Modulus)(e x:ℝ):ℝ:=∫t in (0:ℝ)..x,(euProduct p e t)⁻¹
def euLogSlope(p:Modulus)(e a x:ℝ):ℝ:=(euSlope p x/2+a)/euProduct p e x
def euLog(p:Modulus)(e a x:ℝ):ℝ:=Real.log (euProduct p e x)/2+a*euIntegral p e x
def euWave(p:Modulus)(e a x:ℝ):ℝ:=Real.exp (euLog p e a x)
def euRate(p:Modulus)(e:ℝ):ℝ:=Real.sqrt (euCubic p e)

theorem euProduct_cont(p:Modulus)(e:ℝ):Continuous (euProduct p e):=
    continuous_iff_continuousAt.mpr (fun x=>(euProduct_jet p e x).continuousAt)

theorem euInv_cont(p:Modulus){e:ℝ}(E:e≤0):Continuous (fun x=>(euProduct p e x)⁻¹):=
  (euProduct_cont p e).inv₀ (fun x=>(euProduct_pos p E x).ne')

theorem euIntegral_jet(p:Modulus){e:ℝ}(E:e≤0)(x:ℝ):
    HasDerivAt (euIntegral p e) (euProduct p e x)⁻¹ x:=by
  exact intervalIntegral.integral_hasDerivAt_right ((euInv_cont p E).intervalIntegrable 0 x)
    (euInv_cont p E).stronglyMeasurable.stronglyMeasurableAtFilter (euInv_cont p E).continuousAt

theorem euLog_jet(p:Modulus){e:ℝ}(E:e≤0)(a x:ℝ):
    HasDerivAt (euLog p e a) (euLogSlope p e a x) x:=by
  unfold euLog euLogSlope
  convert (((euProduct_jet p e x).log (euProduct_pos p E x).ne').div_const 2).add
    ((euIntegral_jet p E x).const_mul a) using 1
  ring

theorem euWave_jet(p:Modulus){e:ℝ}(E:e≤0)(a x:ℝ):
    HasDerivAt (euWave p e a) (euWave p e a x*euLogSlope p e a x) x:=by
  exact (euLog_jet p E a x).exp

theorem euRiccati(p:Modulus){e:ℝ}(E:e≤0)(a:ℝ)(A:a^2=euCubic p e)(x:ℝ):
    HasDerivAt (euLogSlope p e a) (potential p x-e-euLogSlope p e a x^2) x:=by
  have R:euProduct p e x≠0:=(euProduct_pos p E x).ne'
  have J:=(((euSlope_jet p x).div_const 2).const_add a).div (euProduct_jet p e x) R
  have H:=euProduct_invariant p e x
  have V:potential p x-e-euLogSlope p e a x^2=
      (euAccel p x/2*euProduct p e x-(euSlope p x/2+a)*euSlope p x)/(euProduct p e x)^2:=by
    unfold euLogSlope
    field_simp [R]
    linear_combination H - 4*A
  rw [V]
  unfold euLogSlope
  convert J using 1
  · funext y;change (euSlope p y/2+a)/euProduct p e y=(a+euSlope p y/2)/euProduct p e y;rw [add_comm]
  · ring

theorem euWave_second(p:Modulus){e:ℝ}(E:e≤0)(a:ℝ)(A:a^2=euCubic p e)(x:ℝ):
    HasDerivAt (deriv (euWave p e a)) ((potential p x-e)*euWave p e a x) x:=by
  have H:deriv (euWave p e a)=fun x=>euWave p e a x*euLogSlope p e a x:=funext fun x=>(euWave_jet p E a x).deriv
  rw [H]
  convert (euWave_jet p E a x).mul (euRiccati p E a A x) using 1
  ring

theorem euRate_pos(p:Modulus){e:ℝ}(E:e≤0):0<euRate p e:=Real.sqrt_pos.mpr (euCubic_pos p E)
theorem euRate_sq(p:Modulus){e:ℝ}(E:e≤0):euRate p e^2=euCubic p e:=Real.sq_sqrt (euCubic_pos p E).le

theorem euWave_lame(p:Modulus){e:ℝ}(E:e≤0)(s:Bool)(x:ℝ):
    lameOp p (euWave p e (if s then euRate p e else -euRate p e)) x=
      e*euWave p e (if s then euRate p e else -euRate p e) x:=by
  have H:(if s then euRate p e else -euRate p e)^2=euCubic p e:=by cases s <;>simp [euRate_sq p E]
  unfold lameOp
  rw [(euWave_second p E _ H x).deriv]
  ring

theorem euWave_pair(p:Modulus){e:ℝ}(E:e≤0)(a x:ℝ):
    euWave p e a x*euWave p e (-a) x=euProduct p e x:=by
  unfold euWave
  rw [←Real.exp_add]
  have H:euLog p e a x+euLog p e (-a) x=Real.log (euProduct p e x):=by unfold euLog;ring
  rw [H,Real.exp_log (euProduct_pos p E x)]

theorem euWronskian(p:Modulus){e:ℝ}(E:e≤0)(a x:ℝ):
    euWave p e a x*deriv (euWave p e (-a)) x-
      deriv (euWave p e a) x*euWave p e (-a) x= -2*a:=by
  rw [(euWave_jet p E (-a) x).deriv,(euWave_jet p E a x).deriv]
  have H:euWave p e a x*(euWave p e (-a) x*euLogSlope p e (-a) x)-
      euWave p e a x*euLogSlope p e a x*euWave p e (-a) x=
      (euWave p e a x*euWave p e (-a) x)*(euLogSlope p e (-a) x-euLogSlope p e a x):=by ring
  rw [H,euWave_pair p E]
  unfold euLogSlope
  field_simp [(euProduct_pos p E x).ne'] <;>ring

#print axioms euWave_lame
#print axioms euWronskian
end AdS5CFT4.Perturbative.GKP.Lame
