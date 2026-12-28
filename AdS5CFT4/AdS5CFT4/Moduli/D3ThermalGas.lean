import AdS5CFT4.Moduli.D3BallRT
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The *independent weak-coupling* massless gas. Both physical occupation
integrals are evaluated from positive exponential modes and ζ(4), not
inserted as Stefan–Boltzmann coefficients. -/
noncomputable section
namespace AdS5CFT4.Moduli.Black.Gas
open MeasureTheory Set Real Filter
open scoped BigOperators

def bose (k p : ℝ) := p^3/(Real.exp (k*p)-1)
def fermi (k p : ℝ) := p^3/(Real.exp (k*p)+1)
def mode (k : ℝ) (n : ℕ) (p : ℝ) := p^3 * Real.exp (-(((n:ℝ)+1)*k*p))

theorem mode_integral {k : ℝ} (hk : 0<k) (n : ℕ) :
    (∫ p in Ioi (0:ℝ), mode k n p) = (6/k^4)*(1/((n:ℝ)+1)^4) := by
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=4) (r:=((n:ℝ)+1)*k)
    (by norm_num) (by positivity)
  norm_num [Real.Gamma_nat_eq_factorial] at e
  unfold mode
  rw [e]
  field_simp
  <;> ring

theorem mode_hasSum {k p : ℝ} (hk : 0<k) (hp : 0<p) :
    HasSum (fun n : ℕ ↦ mode k n p) (bose k p) := by
  let q := Real.exp (-(k*p))
  have hq : 0<q := Real.exp_pos _
  have hlt : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hk hp))
  have hm : ∀n : ℕ, p^3*q*q^n = mode k n p := by
    intro n
    unfold mode q
    rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have he := (hasSum_geometric_of_lt_one hq.le hlt).mul_left (p^3*q)
  simp_rw [hm] at he
  convert he using 1
  unfold bose q
  rw [Real.exp_neg]
  have hx : 1<Real.exp (k*p) := Real.one_lt_exp_iff.mpr (mul_pos hk hp)
  field_simp
  <;> ring

theorem bose_integral {k : ℝ} (hk : 0<k) :
    (∫ p in Ioi (0:ℝ), bose k p) = Real.pi^4/(15*k^4) := by
  have hsum : HasSum (fun n : ℕ ↦ 1/((n:ℝ)+1)^4) (Real.pi^4/90) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have hm : ∀n : ℕ, Integrable (mode k n) (volume.restrict (Ioi 0)) := by
    intro n
    apply Integrable.of_integral_ne_zero
    rw [mode_integral hk]
    positivity
  have hn (n : ℕ) : (∫ p in Ioi (0:ℝ), ‖mode k n p‖) = (6/k^4)*(1/((n:ℝ)+1)^4) := by
    rw [← mode_integral hk]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro p hp
    dsimp only
    rw [Real.norm_eq_abs,abs_of_nonneg]
    unfold mode
    exact mul_nonneg (pow_nonneg hp.le _) (Real.exp_pos _).le
  have he := hasSum_integral_of_summable_integral_norm hm (by
    simpa only [hn] using (hsum.mul_left (6/k^4)).summable)
  have eint : (∫ p in Ioi (0:ℝ), (∑' n : ℕ, mode k n p)) = ∫ p in Ioi (0:ℝ), bose k p :=
    setIntegral_congr_fun measurableSet_Ioi (fun p hp ↦ (mode_hasSum hk hp).tsum_eq)
  rw [eint] at he
  simp only [mode_integral hk] at he
  rw [he.unique (hsum.mul_left (6/k^4))]
  ring

theorem bose_integrable {k : ℝ} (hk : 0<k) : Integrable (bose k) (volume.restrict (Ioi 0)) := by
  apply Integrable.of_integral_ne_zero
  rw [bose_integral hk]
  positivity

theorem fermi_decompose {k p : ℝ} (hk : 0<k) (hp : 0<p) :
    fermi k p = bose k p-2*bose (2*k) p := by
  have h : 1<Real.exp (k*p) := Real.one_lt_exp_iff.mpr (mul_pos hk hp)
  have e : Real.exp ((2*k)*p)=Real.exp (k*p)^2 := by rw [sq,← Real.exp_add]; congr 1 <;> ring
  unfold bose fermi
  rw [e]
  generalize Real.exp (k*p) = X at h ⊢
  rw [show X^2-1=(X-1)*(X+1) by ring]
  have h1 : X-1≠0 := (sub_pos.mpr h).ne'
  have h2 : X+1≠0 := by linarith
  field_simp [h1,h2]
  <;> ring

theorem fermi_integral {k : ℝ} (hk : 0<k) :
    (∫ p in Ioi (0:ℝ), fermi k p) = (7/8)*(Real.pi^4/(15*k^4)) := by
  have h2 : 0<2*k := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun p hp ↦ fermi_decompose hk hp),
    integral_sub (bose_integrable hk) ((bose_integrable h2).const_mul 2),
    integral_const_mul,bose_integral hk,bose_integral h2]
  ring

theorem fermi_integrable {k : ℝ} (hk : 0<k) : Integrable (fermi k) (volume.restrict (Ioi 0)) := by
  apply Integrable.of_integral_ne_zero
  rw [fermi_integral hk]
  positivity

/-- 4π angular integration/(2π)³, adjoint color multiplicity and
6 real scalars + 2 transverse vector bosons; four Weyl ×2 fermions. -/
def freeEnergyDensity (dim T : ℝ) := (4*Real.pi/(2*Real.pi)^3)*dim*
  (∫ p in Ioi (0:ℝ), (6+2)*bose T⁻¹ p+(4*2)*fermi T⁻¹ p)

theorem free_density {T : ℝ} (hT : 0<T) (dim : ℝ) :
    freeEnergyDensity dim T = Real.pi^2*dim*T^4/2 := by
  have hk := inv_pos.mpr hT
  rw [freeEnergyDensity,integral_add ((bose_integrable hk).const_mul _) ((fermi_integrable hk).const_mul _),
    integral_const_mul,integral_const_mul,bose_integral hk,fermi_integral hk]
  field_simp
  <;> ring

/-- For massless E=|p| the spatial trace of the one-particle stress is
Σ pᵢ²/E=E, including p=0 in the totalized convention. Hence averaged
isotropic pressure in three spatial directions is energy density/3. -/
theorem massless_spatial_trace (p : BallSpace) : (∑ i, p i ^ 2)/‖p‖=‖p‖ := by
  rw [← EuclideanSpace.real_norm_sq_eq]
  by_cases h : p=0
  · simp [h]
  · field_simp

def freeEntropy (dim T : ℝ) := (freeEnergyDensity dim T+freeEnergyDensity dim T/3)/T

theorem free_entropy {T : ℝ} (hT : 0<T) (dim : ℝ) :
    freeEntropy dim T = (2/3)*Real.pi^2*dim*T^3 := by
  rw [freeEntropy,free_density hT]
  field_simp
  <;> ring

#print axioms bose_integral
#print axioms fermi_integral
#print axioms free_entropy
end AdS5CFT4.Moduli.Black.Gas
