import AdS5CFT4.Gauge.CenterWallFourier
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual three-dimensional momentum radial measure, relative periodic
bosonic and antiperiodic fermionic determinant winding representation.
The Gaussian logarithm expansion and physical on-shell screening counts
are thermal perturbation inputs; integration and summation are actual. -/
noncomputable section
namespace AdS5CFT4.Gauge.CenterWall
open Real MeasureTheory Set

def expMode (T : ℝ) (n : ℕ) (p : ℝ) : ℝ := p^2*exp (-(n/T*p))

def coefficient (q : ℝ) (n:ℕ) : ℝ :=
  (1-(-1:ℝ)^n)*(1-cos (2*π*n*q))/n

def momentum (T q : ℝ) (n:ℕ) (p:ℝ) : ℝ :=
  coefficient q n * expMode T n p

theorem radial {T : ℝ} (hT : 0<T) {n : ℕ} (hn : 0<n) :
    (∫ p in Ioi (0:ℝ),expMode T n p)=2*(T/n)^3 := by
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3) (r:=(n:ℝ)/T) (by norm_num) (by positivity)
  have G : Gamma 3=2 := by norm_num [show (3:ℝ)=((2:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial]
  rw [G] at H
  norm_num [Real.rpow_natCast,expMode] at H ⊢
  rw [H]
  ring

theorem coefficient_nonneg (q : ℝ) (n:ℕ) : 0≤coefficient q n := by
  unfold coefficient
  apply div_nonneg _ (by positivity)
  apply mul_nonneg _ (sub_nonneg.mpr (cos_le_one _))
  apply sub_nonneg.mpr
  calc (-1:ℝ)^n ≤ |(-1:ℝ)^n| := le_abs_self _
       _ = 1 := by simp

theorem momentum_nonneg (T q : ℝ) (n:ℕ) (p:ℝ) : 0≤momentum T q n p := by
  unfold momentum expMode
  exact mul_nonneg (coefficient_nonneg q n) (by positivity)

theorem momentum_integral {T : ℝ} (hT : 0<T) (q:ℝ) (n:ℕ) :
    (∫ p in Ioi (0:ℝ),momentum T q n p)=2*T^3*winding q n := by
  by_cases h : n=0
  · subst n
    simp [momentum,coefficient,winding]
  · unfold momentum
    rw [integral_const_mul, radial hT (Nat.pos_of_ne_zero h)]
    unfold coefficient winding
    have hn:(n:ℝ)≠0:=by exact_mod_cast h
    field_simp

theorem all_modes {T q : ℝ} (hT : 0<T) (hq : q∈Icc (0:ℝ) 1) :
    (∫ p in Ioi (0:ℝ),∑' n:ℕ,momentum T q n p)
      = 2*T^3*(π^4/3*profile q) := by
  have J : ∀ n:ℕ,Integrable (momentum T q n) (volume.restrict (Ioi 0)) := by
    intro n
    by_cases h:n=0
    · subst n
      have E : momentum T q 0 = (fun _=>0) := by ext p; simp [momentum,coefficient]
      rw [E]; exact integrable_zero _ _ _
    · have j:Integrable (expMode T n) (volume.restrict (Ioi 0)):=by
        apply Integrable.of_integral_ne_zero
        rw [radial hT (Nat.pos_of_ne_zero h)]
        positivity
      exact j.const_mul _
  have N (n:ℕ) : (∫ p in Ioi (0:ℝ),‖momentum T q n p‖)=2*T^3*winding q n:=by
    rw [←momentum_integral hT q n]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro p hp
    exact abs_of_nonneg (momentum_nonneg T q n p)
  have S:HasSum (fun n:ℕ=>2*T^3*winding q n) (2*T^3*(π^4/3*profile q)):=
    (physical_sum hq).mul_left _
  have A:=hasSum_integral_of_summable_integral_norm J (by simpa only [N] using S.summable)
  simp only [momentum_integral hT] at A
  exact A.unique S

#print axioms radial
#print axioms all_modes
end AdS5CFT4.Gauge.CenterWall
