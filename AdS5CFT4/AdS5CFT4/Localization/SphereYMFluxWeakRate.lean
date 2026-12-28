import AdS5CFT4.Localization.SphereYMFluxContourBound
import Mathlib.Analysis.SpecialFunctions.Arcosh
/-! # Subcritical compact sphere: true positive one-flux decay exponent
Parametrize the subcritical extensive Laguerre coefficient by 4 cosh² u.
The explicitly positive rate sinh(2u)−2u tends to zero at u=0; no conclusion
about the full sum of arbitrary fluxes or the critical Airy regime. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SphereYMHeat
open HighWinding
def weakRadius (u : ℝ) : ℝ := exp (-(2*u))
def weakLaguerreArg (u : ℝ) : ℝ := 4*cosh u^2
def weakFluxRate (u : ℝ) : ℝ := sinh (2*u)-2*u
def compactArea (u : ℝ) : ℝ := π^2/cosh u^2
theorem weak_radius_pos (u : ℝ) : 0<weakRadius u := exp_pos _
theorem weak_radius_lt {u : ℝ} (hu : 0<u) : weakRadius u<1 :=
  exp_lt_one_iff.mpr (by linarith)
theorem weak_rate_pos {u : ℝ} (hu : 0<u) : 0<weakFluxRate u :=
  sub_pos.mpr (self_lt_sinh_iff.mpr (by linarith))
theorem weak_rate_zero : weakFluxRate 0=0 := by simp [weakFluxRate]
theorem weak_rate_cont : Continuous weakFluxRate := by unfold weakFluxRate;fun_prop
theorem area_lt {u : ℝ} (hu : 0<u) : compactArea u<π^2 := by
  unfold compactArea
  have C : 1<cosh u := Real.one_lt_cosh.mpr hu.ne'
  have Q : 1<cosh u^2 := by nlinarith
  exact (div_lt_iff₀ (by positivity : 0<cosh u^2)).2 (by nlinarith [mul_pos (sq_pos_of_pos pi_pos) (sub_pos.mpr Q)])
theorem area_cover {a : ℝ} (ha : 0<a) (ha' : a<π^2) :
    ∃u : ℝ, 0<u ∧ compactArea u=a := by
  have P : 1<π/sqrt a := by
    have B : sqrt a < π := by nlinarith [sq_sqrt ha.le,sqrt_nonneg a,pi_pos]
    exact (one_lt_div (sqrt_pos.2 ha)).2 B
  let u := arcosh (π/sqrt a)
  refine ⟨u,arcosh_pos P,?_⟩
  unfold compactArea u
  rw [cosh_arcosh P.le,div_pow,sq_sqrt ha.le]
  field_simp [ha.ne',pi_ne_zero]
theorem weak_rate_identity (u : ℝ) :
    weakLaguerreArg u/2-weakLaguerreArg u*weakRadius u/(1+weakRadius u)+log (weakRadius u)=weakFluxRate u := by
  let x:=exp u
  have X : x≠0 := (exp_pos u).ne'
  have H : weakRadius u=(x^2)⁻¹ := by unfold weakRadius x;rw [exp_neg,←exp_natCast_mul];norm_num
  have J : log (weakRadius u)= -(2*u) := log_exp _
  unfold weakLaguerreArg weakFluxRate
  rw [J,H,cosh_eq,sinh_eq,exp_neg,exp_neg]
  have N : 1+(x^2)⁻¹≠0 := by positivity
  have E : exp (2*u)=x^2 := by unfold x;rw [←exp_natCast_mul];norm_num
  rw [E]
  change 4*((x+x⁻¹)/2)^2/2-4*((x+x⁻¹)/2)^2*(x^2)⁻¹/(1+(x^2)⁻¹)-2*u=
      (x^2-(x^2)⁻¹)/2-2*u
  field_simp [X,N];ring
def laguerreFlux (N : ℕ) (a : ℝ) : ℝ :=
  exp (-(N:ℝ)*a/2)*associatedAtNeg N (-(N:ℝ)*a)/N
#print axioms area_cover
#print axioms weak_rate_identity
end AdS5CFT4.Localization.SphereYMHeat
