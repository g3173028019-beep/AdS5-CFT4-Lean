import AdS5CFT4.Moduli.D3OutgoingReference
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! The incident plane wave's s-wave projection in six transverse
dimensions. In a polar sphere frame its angular weight is sin⁴θ;
averaging the actual plane wave is not a choice of spherical Bessel
coefficient. The four spectator angles cancel in the normalized
projection. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Plane
open Complex Real Set Filter MeasureTheory
open scoped Topology
def weight(θ:ℝ):ℝ:=Real.sin θ^4
def mass:ℝ:=∫θ in (0:ℝ)..π,weight θ
def s (k:ℕ)(x θ:ℝ):ℂ:=(weight θ:ℂ)*(I*(Real.cos θ:ℂ))^k*
    Complex.exp (I*(x:ℂ)*(Real.cos θ:ℂ))
def av(k:ℕ)(x:ℝ):ℂ:=(∫ θ in (0:ℝ)..π,s k x θ)/(mass:ℂ)
theorem mass_positive:0<mass:=by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop [weight] : Continuous weight).intervalIntegrable ..) ?_ Real.pi_pos
  intro x h;exact pow_pos (Real.sin_pos_of_pos_of_lt_pi h.1 h.2) _
theorem sct(k:ℕ)(x:ℝ):Continuous (s k x):=by unfold s weight;fun_prop
theorem sj(k:ℕ)(x θ:ℝ):HasDerivAt (fun y↦s k y θ) (s (k+1) x θ) x:=by
  have h:HasDerivAt (fun z:ℂ↦I*z*(Real.cos θ:ℂ)) (I*(Real.cos θ:ℂ)) (x:ℂ):=by
    simpa using (((hasDerivAt_id (x:ℂ)).const_mul I).mul_const (Real.cos θ:ℂ))
  have p:=h.cexp.comp_ofReal.const_mul ((weight θ:ℂ)*(I*(Real.cos θ:ℂ))^k)
  apply p.congr_deriv;simp [s,pow_succ];ring
theorem snorm(k:ℕ)(x θ:ℝ):‖s k x θ‖≤1:=by
  have sinb:|Real.sin θ|≤1:=Real.abs_sin_le_one _
  have cosb:|Real.cos θ|≤1:=Real.abs_cos_le_one _
  have en:‖Complex.exp (I*(x:ℂ)*(Real.cos θ:ℂ))‖=1:=by simp [Complex.norm_exp,mul_assoc,←Complex.ofReal_mul]
  simp only [s,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,weight,abs_pow,norm_I,one_mul,en,mul_one]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) sinb) (by positivity) (pow_le_one₀ (abs_nonneg _) cosb)
theorem av_jet (k:ℕ)(x:ℝ):HasDerivAt (av k) (av (k+1) x) x:=by
  have der:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a:=0) (b:=π)
    (μ:=volume) (F:=s k) (F':=s (k+1)) (bound:=fun _↦(1:ℝ)) (x₀:=x) (s:=Set.univ)
    univ_mem (Eventually.of_forall (fun y↦(sct k y).aestronglyMeasurable))
    ((sct k x).intervalIntegrable ..) ((sct (k+1) x).aestronglyMeasurable)
    (Eventually.of_forall (fun t _ y _↦snorm (k+1) y t)) intervalIntegrable_const
    (Eventually.of_forall (fun θ _ y _↦sj k y θ))
  unfold av;exact der.2.div_const _
theorem incident_zero:av 0 0=1:=by
  rw [av]
  simp only [s,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,pow_zero,mul_one,
    intervalIntegral.integral_ofReal]
  exact div_self (by exact_mod_cast mass_positive.ne')

#print axioms av_jet
end AdS5CFT4.Moduli.Absorb.Plane
