import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/-! # Genuine perturbative N=2* one-loop mass kernel
The renormalized Barnes product is defined by its convergent log modes.
Writing n=j+1, each curvature mode is
  2 x²(3n²+x²)/(n(n²+x²)²).
All pointwise estimates below hold on the entire real axis; they are
not Taylor expansions applied to unbounded Gaussian eigenvalues. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MassKernel

def p (j : ℕ) := (j:ℝ)+1
def a (j : ℕ) (x : ℝ) := p j*log (1+x^2/(p j)^2)-x^2/(p j)
def a' (j : ℕ) (x : ℝ) := -2*x^3/(p j*((p j)^2+x^2))
def curvature (j : ℕ) (x : ℝ) := 2*x^2*(3*(p j)^2+x^2)/(p j*((p j)^2+x^2)^2)
def ell (x : ℝ) := ∑' j,a j x
def slope (x : ℝ) := ∑' j,a' j x
def kernel (x : ℝ) := ∑' j,curvature j x
def moment (s : ℕ) := ∑' j,1/(p j)^s

theorem p_pos (j : ℕ) : 0<p j := by unfold p;positivity
theorem sum_moment {s : ℕ} (hs : 1<s) : Summable (fun j ↦1/(p j)^s) := by
  have h := (Real.summable_one_div_nat_pow.mpr hs).comp_injective (i:=fun n : ℕ ↦ n+1) (fun i j h ↦ by change i+1=j+1 at h;omega)
  simpa [p,Function.comp_def] using h

theorem da (j : ℕ) (x : ℝ) : HasDerivAt (a j) (a' j x) x := by
  have P := p_pos j
  have h := (hasDerivAt_id' x).pow 2
  have D := (((((h.div_const ((p j)^2)).const_add 1).log (by change (1+x^2/(p j)^2)≠0;positivity)).const_mul (p j))).sub (h.div_const (p j))
  apply D.congr_deriv
  unfold a';dsimp;field_simp;ring

theorem da' (j : ℕ) (x : ℝ) : HasDerivAt (a' j) (-curvature j x) x := by
  have P := p_pos j
  have h := (hasDerivAt_id' x)
  have D := ((h.pow 3).const_mul (-2)).div (((h.pow 2).const_add ((p j)^2)).const_mul (p j)) (by change p j*((p j)^2+x^2)≠0;positivity)
  apply D.congr_deriv
  unfold curvature;dsimp;field_simp;ring

theorem mode_bounds (j : ℕ) (x : ℝ) :
    0≤curvature j x ∧ curvature j x≤6*x^2/(p j)^3 ∧
    curvature j x≤3*|x|/(p j)^2 := by
  have P := p_pos j
  have d : 0<(p j)^2+x^2 := by positivity
  have g : curvature j x≤6*x^2/(p j*((p j)^2+x^2)) := by
    unfold curvature;field_simp
    nlinarith only [mul_nonneg (sq_nonneg x) (sq_nonneg x),pow_nonneg P.le 2]
  refine ⟨by unfold curvature;positivity,?_,?_⟩
  · apply g.trans;field_simp
    nlinarith only [mul_nonneg (show 0≤x^4 by positivity) P.le]
  · apply g.trans
    have A : 2*p j*|x|≤(p j)^2+x^2 := by nlinarith [sq_nonneg (p j-|x|),sq_abs x]
    have H := mul_le_mul_of_nonneg_left A (abs_nonneg x)
    field_simp
    have T : |x| *(2*p j*|x|)=2*p j*x^2 := by rw [show |x| *(2*p j*|x|)=2*p j*|x|^2 by ring,sq_abs]
    nlinarith only [H,T]

theorem slope_norm (j : ℕ) (x : ℝ) : ‖a' j x‖≤2*|x|^3/(p j)^3 := by
  have P := p_pos j
  have D : 0<p j*((p j)^2+x^2) := by positivity
  unfold a';rw [norm_eq_abs,abs_div,abs_of_pos D,abs_mul,abs_pow];norm_num
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [mul_nonneg P.le (sq_nonneg x)]

theorem bounds (x : ℝ) : 0≤kernel x ∧ kernel x≤6*x^2*moment 3 ∧ kernel x≤3*|x| * moment 2 := by
  have C := (sum_moment (by decide : 1<3)).mul_left (6*x^2)
  have D := (sum_moment (by decide : 1<2)).mul_left (3*|x|)
  have S : Summable (fun j ↦curvature j x) := Summable.of_nonneg_of_le (fun j ↦(mode_bounds j x).1)
    (fun j ↦ (mode_bounds j x).2.1.trans_eq (by ring)) C
  refine ⟨tsum_nonneg (fun j ↦(mode_bounds j x).1),?_,?_⟩
  · rw [kernel,moment,←tsum_mul_left]
    exact S.tsum_le_tsum (fun j ↦ (mode_bounds j x).2.1.trans_eq (by ring)) C
  · rw [kernel,moment,←tsum_mul_left]
    exact S.tsum_le_tsum (fun j ↦ (mode_bounds j x).2.2.trans_eq (by ring)) D

#print axioms bounds
end AdS5CFT4.Localization.MassKernel
