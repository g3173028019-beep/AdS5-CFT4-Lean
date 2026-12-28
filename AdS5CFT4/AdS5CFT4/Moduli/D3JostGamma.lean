import AdS5CFT4.Moduli.D3DilatonMatching
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An absolutely convergent rotated-Laplace representation for the
six-dimensional outgoing free radial mode. Its incoming-end amplitude
will be evaluated by an ordinary Gamma integral rather than assuming a
Hankel connection coefficient. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Jost
open Complex Real Filter Set MeasureTheory
open scoped Topology
def p:ℝ:=3/2
def base(t:ℝ):ℝ:=Real.exp (-t)*t^p
def ray(a b t:ℝ):ℂ:=(a:ℂ)+I*(b:ℂ)*(t:ℂ)
def integrand(a b t:ℝ):ℂ:=(base t:ℂ)*(ray a b t)^(p:ℂ)
def moment(a b:ℝ):ℂ:=∫ t in Ioi (0:ℝ),integrand a b t
def Z:ℝ:= (3/2)*sqrt (2*π)
def freeDatum:ℂ:=moment 0 1/(Z:ℂ)

theorem positive_Z:0<Z:=by unfold Z;positivity
theorem native_integrable (q:ℝ) (h:-1<q):
    IntegrableOn (fun t:ℝ↦Real.exp (-t)*t^q) (Ioi 0) :=by
  simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent (s:=q+1) (by linarith)
theorem angularGamma : Real.Gamma (5/2)=3*sqrt π/4 :=by
  rw [show (5/2:ℝ)=1/2+1+1 by norm_num,Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
theorem base_integral : (∫t in Ioi (0:ℝ),base t)=3*sqrt π/4 :=by
  rw [←angularGamma,Real.Gamma_eq_integral (by norm_num : (0:ℝ)<5/2)]
  simp [base,p];norm_num
theorem cube_integral : (∫ t in Ioi (0:ℝ),Real.exp (-t)*t^3)=6 :=by
  have one:=Real.Gamma_eq_integral (by norm_num : (0:ℝ)<(3:ℕ)+1)
  have g:=Real.Gamma_nat_eq_factorial 3
  rw [one] at g
  norm_num [Nat.factorial] at g
  exact g

theorem moment_zero : moment 0 1=(I^(p:ℂ))*6 :=by
  unfold moment
  calc
    _ = ∫t in Ioi (0:ℝ), I^(p:ℂ)*((Real.exp (-t)*t^3:ℝ):ℂ) :=by
      apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
      change 0<t at ht
      have eq:ray 0 1 t=(t:ℂ)*I:=by simp [ray,mul_comm]
      rw [integrand,eq,Complex.ofReal_mul_cpow ht.le,←Complex.ofReal_cpow ht.le]
      have sq:t^p*t^p=t^3:=by rw [←Real.rpow_add ht p p,show p+p=3 by norm_num [p]];norm_num
      change (base t:ℂ)*(((t^p:ℝ):ℂ)*I^(p:ℂ))=I^(p:ℂ)*((Real.exp (-t)*t^3:ℝ):ℂ)
      rw [base,Complex.ofReal_mul,Complex.ofReal_mul]
      calc
        _ = I^(p:ℂ)*((Real.exp (-t):ℝ):ℂ)*((t^p:ℝ):ℂ)*((t^p:ℝ):ℂ):=by ring
        _ = _ :=by rw [mul_assoc _ _ ((t^p:ℝ):ℂ),←Complex.ofReal_mul,sq];push_cast;ring
    _ = _ :=by rw [integral_const_mul,integral_complex_ofReal,cube_integral];norm_num

theorem datum_norm:‖freeDatum‖^2=8/π :=by
  have h:0<2*π:=by positivity
  rw [freeDatum,moment_zero,norm_div,norm_mul,Complex.norm_cpow_real,norm_I,Real.one_rpow]
  simp [Z,Real.norm_eq_abs,abs_of_pos,Real.sqrt_pos.mpr h,div_pow,mul_pow,Real.sq_sqrt h.le]
  field_simp <;> ring_nf <;> rw [Real.sq_sqrt Real.pi_pos.le]

#print axioms datum_norm
end AdS5CFT4.Moduli.Absorb.Jost
