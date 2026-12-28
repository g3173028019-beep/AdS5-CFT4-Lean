import AdS5CFT4.Perturbative.ThermalScalarRadialForm
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Actual Gaussian trial radial mode and curved Rayleigh upper bound

Use the true Gaussian radial integrals, including the curved kinetic
term r^5 |χ'|². The trial function saturates the flat lower bound and
gives an upper bound for the curved form, not an assertion that it is
the exact global AdS eigenfunction.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalScalar
open Real Set MeasureTheory Filter
open scoped Topology

def gauss (k r : ℝ) := exp (-(k/2)*r^2)
def gaussD (k r : ℝ) := -k*r*gauss k r
def gm (k : ℝ) (m : ℕ) (r : ℝ) := r^(2*m+1)*exp (-k*r^2)

theorem gauss_deriv (k r : ℝ) : HasDerivAt (gauss k) (gaussD k r) r := by
  have E := (((hasDerivAt_id r).pow 2).const_mul (-(k/2))).exp
  convert E using 1
  · rfl
  · unfold gaussD gauss
    simp only [id,Pi.pow_apply,one_mul]
    ring

theorem gauss_sq (k r : ℝ) : gauss k r^2=exp (-k*r^2) := by
  unfold gauss
  rw [pow_two,←exp_add]
  congr 1
  ring

theorem gm_value {k : ℝ} (hk : 0<k) (m : ℕ) :
    (∫ r in Ioi (0:ℝ),gm k m r)=m.factorial/(2*k^(m+1)) := by
  have G := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((2*m+1:ℕ):ℝ))
    (b:=k) (by norm_num) (by linarith [Nat.cast_nonneg (2*m+1) (α:=ℝ)]) hk
  have A : (((2*m+1:ℕ):ℝ)+1)/2=(m:ℝ)+1 := by push_cast;ring
  have B : -(((2*m+1:ℕ):ℝ)+1)/2= -((m+1:ℕ):ℝ) := by push_cast;ring
  rw [A,B,Real.Gamma_nat_eq_factorial,Real.rpow_neg hk.le,Real.rpow_natCast] at G
  simp only [Real.rpow_natCast,Real.rpow_two] at G
  unfold gm
  rw [G]
  ring

theorem gm_integrable {k : ℝ} (hk : 0<k) (m : ℕ) :
    IntegrableOn (gm k m) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [gm_value hk]
  positivity

theorem gauss_mass_density (k r : ℝ) : massDensity (gauss k) r=gm k 1 r := by
  rw [massDensity,gauss_sq]
  rfl
theorem gauss_potential_density (k r : ℝ) : momentDensity (gauss k) r=gm k 2 r := by
  rw [momentDensity,gauss_sq]
  rfl
theorem gauss_deriv_density (k r : ℝ) : derivDensity (gaussD k) r=k^2*gm k 2 r := by
  unfold derivDensity gaussD gm
  rw [mul_pow,mul_pow,gauss_sq]
  ring
theorem gauss_curved_density (k r : ℝ) : momentDensity (gaussD k) r=k^2*gm k 3 r := by
  unfold momentDensity gaussD gm
  rw [mul_pow,mul_pow,gauss_sq]
  ring

theorem gauss_decay {k : ℝ} (hk : 0<k) :
    Tendsto (fun r:ℝ=>r^4*gauss k r^2) atTop (𝓝 0) := by
  have T := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) k hk).comp
    (tendsto_id.atTop_pow₀ (by decide : (2:ℕ)≠0))
  apply T.congr
  intro r
  simp only [Function.comp_apply,id,Real.rpow_two,gauss_sq]
  ring

def gaussCore {k : ℝ} (hk : 0<k) : RadialCore where
  val := gauss k
  d := gaussD k
  fder := gauss_deriv k
  dcont := by unfold gaussD gauss;fun_prop
  massI := by rw [funext (gauss_mass_density k)];exact gm_integrable hk 1
  kineticI := by rw [funext (gauss_deriv_density k)];exact (gm_integrable hk 2).const_mul _
  potentialI := by rw [funext (gauss_potential_density k)];exact gm_integrable hk 2
  curvedI := by rw [funext (gauss_curved_density k)];exact (gm_integrable hk 3).const_mul _
  massP := by simp_rw [gauss_mass_density,gm_value hk];positivity
  decay := gauss_decay hk

theorem gauss_mass {k : ℝ} (hk : 0<k) : mass (gaussCore hk)=1/(2*k^2) := by
  change (∫ r in Ioi (0:ℝ),massDensity (gauss k) r)=_
  simp_rw [gauss_mass_density,gm_value hk]
  norm_num
theorem gauss_kinetic {k : ℝ} (hk : 0<k) : kinetic (gaussCore hk)=1/k := by
  change (∫ r in Ioi (0:ℝ),derivDensity (gaussD k) r)=_
  simp_rw [gauss_deriv_density,integral_const_mul,gm_value hk]
  norm_num
  field_simp [hk.ne'] <;>ring
theorem gauss_potential {k : ℝ} (hk : 0<k) : potential (gaussCore hk)=1/k^3 := by
  change (∫ r in Ioi (0:ℝ),momentDensity (gauss k) r)=_
  simp_rw [gauss_potential_density,gm_value hk]
  norm_num
  field_simp [hk.ne'] <;>ring
theorem gauss_curved {k : ℝ} (hk : 0<k) : curved (gaussCore hk)=3/k^2 := by
  change (∫ r in Ioi (0:ℝ),momentDensity (gaussD k) r)=_
  simp_rw [gauss_curved_density,integral_const_mul,gm_value hk]
  norm_num
  field_simp [hk.ne'] <;>ring

theorem actual_gaussian_rayleigh {k : ℝ} (hk : 0<k) :
    rayleigh k (gaussCore hk)=4*k+6 := by
  rw [rayleigh,gauss_mass hk,gauss_kinetic hk,gauss_potential hk,gauss_curved hk]
  field_simp [hk.ne'] <;>ring

theorem actual_gaussian_mean_radius_sq {k : ℝ} (hk : 0<k) :
    potential (gaussCore hk)/mass (gaussCore hk)=2/k := by
  rw [gauss_potential hk,gauss_mass hk]
  field_simp [hk.ne'] <;>ring

#print axioms actual_gaussian_rayleigh
#print axioms actual_gaussian_mean_radius_sq
end AdS5CFT4.Perturbative.ThermalScalar
