import AdS5CFT4.Perturbative.InclusiveBPSRealPhase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Virtual Sudakov triangle in the positive Euclidean parameter region

For 0<a=-epsilon<1 the analytically continued dimensionally regularized
one-mass Feynman triangle has a Schwinger measure t^(-a) and two
on-shell edges, so the Symanzik denominator is Q x z. We evaluate
its actual Schwinger integral and simplex slice, keeping both endpoint
powers. The Wick rotation/loop Gaussian measure for D=4+2a and the
known one-loop BPS numerator -2q² are physical regularization inputs.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InclusiveBPS
open Real Set MeasureTheory
open scoped Topology

def triangleSimplex (a : ℝ) : ℝ :=
  ∫ x in Ioo (0:ℝ) 1, ∫ z in Ioo (0:ℝ) (1-x), x^(a-1)*z^(a-1)

theorem simplex_slice {a x : ℝ} (ha : 0<a) (hx : x∈Ioo (0:ℝ) 1) :
    (∫ z in Ioo (0:ℝ) (1-x), x^(a-1)*z^(a-1)) =
      (1/a)*betaDensity a (a+1) x := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [hx.2]),
    intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1<a-1)),
    show a-1+1=a by ring,Real.zero_rpow ha.ne',sub_zero]
  unfold betaDensity
  rw [show a+1-1=a by ring]
  ring

theorem virtual_simplex_exact {a : ℝ} (ha : 0<a) :
    triangleSimplex a=Gamma a^2/Gamma (1+2*a) := by
  rw [triangleSimplex]
  calc
    _ = ∫ x in Ioo (0:ℝ) 1,(1/a)*betaDensity a (a+1) x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      exact simplex_slice ha hx
    _ = (1/a)*(Gamma a*Gamma (a+1)/Gamma (a+(a+1))) := by
      rw [integral_const_mul, ←beta_mass ha (by positivity : 0<a+1)]
    _ = _ := by
      rw [Real.Gamma_add_one ha.ne',show a+(a+1)=1+2*a by ring]
      field_simp <;> ring

theorem simplex_outer_L1 {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun x : ℝ=>∫ z in Ioo (0:ℝ) (1-x),x^(a-1)*z^(a-1)) (Ioo 0 1) := by
  apply ((beta_L1 ha (by positivity : 0<a+1)).const_mul (1/a)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (simplex_slice ha hx).symm

def properTime (a Q x z : ℝ) :=
  ∫ t in Ioi (0:ℝ), t^(-a)*exp (-(Q*x*z*t))

theorem proper_time_exact {a Q x z : ℝ} (ha : a<1) (hQ : 0<Q)
    (hx : 0<x) (hz : 0<z) :
    properTime a Q x z=Gamma (1-a)*Q^(a-1)*x^(a-1)*z^(a-1) := by
  have P : 0<Q*x*z := by positivity
  unfold properTime
  rw [show -a=1-a-1 by ring,Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) P,
    one_div,Real.inv_rpow P.le,←Real.rpow_neg P.le,show -(1-a)=a-1 by ring,
    Real.mul_rpow (by positivity : 0≤Q*x) hz.le,Real.mul_rpow hQ.le hx.le]
  ring

/-- Positive Euclidean Schwinger triangle, before the timelike phase. -/
def triangle (a Q : ℝ) :=
  ∫ x in Ioo (0:ℝ) 1, ∫ z in Ioo (0:ℝ) (1-x), properTime a Q x z

theorem virtual_triangle_exact {a Q : ℝ} (ha : 0<a) (h1 : a<1) (hQ : 0<Q) :
    triangle a Q=Gamma (1-a)*Q^(a-1)*Gamma a^2/Gamma (1+2*a) := by
  have E (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
      (∫ z in Ioo (0:ℝ) (1-x),properTime a Q x z) =
        (Gamma (1-a)*Q^(a-1))*(∫ z in Ioo (0:ℝ) (1-x), x^(a-1)*z^(a-1)) := by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    rw [proper_time_exact h1 hQ hx.1 hz.1]
    ring
  unfold triangle
  rw [show (∫ x in Ioo (0:ℝ) 1,∫ z in Ioo (0:ℝ) (1-x),properTime a Q x z)=
      ∫ x in Ioo (0:ℝ) 1,(Gamma (1-a)*Q^(a-1))*(∫ z in Ioo (0:ℝ) (1-x),x^(a-1)*z^(a-1)) from
        setIntegral_congr_fun measurableSet_Ioo E,integral_const_mul,
    ←triangleSimplex,virtual_simplex_exact ha]
  ring

#print axioms virtual_simplex_exact
#print axioms simplex_outer_L1
#print axioms virtual_triangle_exact
end AdS5CFT4.Perturbative.InclusiveBPS
