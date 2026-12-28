import AdS5CFT4.Moduli.CoulombWZLevel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A smooth angular-form representative on the genuine S5 toric
simplex x₁+x₂+x₃=1, x_i=|z_i|². Its cutoff vanishes near a collapsed
angle and equals one before x_i=1/3. This keeps the local a_i forms
away from their angular axis singularities. The vertical normalization
is a genuine integral over that simplex and the three periodic angles,
not a copied anomaly normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWZ.Angular
open Real Set MeasureTheory
open scoped Interval

def cut (x:ℝ):ℝ:=smoothTransition (6*x-1/2)

theorem cut_smooth {n:ℕ∞}:ContDiff ℝ n cut:=by
  unfold cut;exact smoothTransition.contDiff.comp (by fun_prop)

theorem cut_zero {x:ℝ}(h:x≤1/12):cut x=0:=
  smoothTransition.zero_of_nonpos (by linarith)

theorem cut_one {x:ℝ}(h:1/4≤x):cut x=1:=
  smoothTransition.one_of_one_le (by linarith)

theorem cut_bounds(x:ℝ):0≤cut x ∧ cut x≤1:=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem cut_deriv_zero_low {x:ℝ}(h:x≤1/12):deriv cut x=0:=by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall fun y=>by rw [cut_zero h];exact (cut_bounds y).1

theorem cut_deriv_zero_high {x:ℝ}(h:1/4≤x):deriv cut x=0:=by
  apply IsLocalMax.deriv_eq_zero
  exact Filter.Eventually.of_forall fun y=>by rw [cut_one h];exact (cut_bounds y).2

theorem deriv_support {x:ℝ}(h:deriv cut x≠0):1/12<x ∧ x<1/4:=
  ⟨lt_of_not_ge (fun e=>h (cut_deriv_zero_low e)),
    lt_of_not_ge (fun e=>h (cut_deriv_zero_high e))⟩

theorem deriv_cont:Continuous (deriv cut):=
  (cut_smooth (n:=1)).continuous_deriv (by norm_num)

theorem actual_FTC {b:ℝ}(h:1/4≤b):(∫t in (0:ℝ)..b,deriv cut t)=1:=by
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _=>(cut_smooth (n:=1)).differentiable (by norm_num) t)
    (deriv_cont.intervalIntegrable _ _),cut_one h,cut_zero (by norm_num),sub_zero]

def verticalDensity(x y:ℝ):ℝ:=deriv cut x*deriv cut y*cut (1-x-y)

theorem vertical_product(x y:ℝ):
    verticalDensity x y=deriv cut x*deriv cut y:=by
  by_cases hx:deriv cut x=0
  · simp [verticalDensity,hx]
  by_cases hy:deriv cut y=0
  · simp [verticalDensity,hy]
  have H:=deriv_support hx
  have J:=deriv_support hy
  unfold verticalDensity
  rw [cut_one (by linarith [H.2,J.2] : 1/4≤1-x-y),mul_one]

theorem vertical_outside_simplex{x y:ℝ}(h:1≤x+y):
    verticalDensity x y=0:=by
  rw [vertical_product]
  by_contra H
  have U:=deriv_support (x:=x) (fun hx=>H (by simp [hx]))
  have V:=deriv_support (x:=y) (fun hy=>H (by simp [hy]))
  linarith [U.2,V.2]

def simplexIntegral:ℝ:=∫x in (0:ℝ)..1,∫y in (0:ℝ)..(1-x),verticalDensity x y

theorem inner_simplex(x:ℝ):
    (∫y in (0:ℝ)..(1-x),verticalDensity x y)=deriv cut x:=by
  simp_rw [vertical_product]
  rw [intervalIntegral.integral_const_mul]
  by_cases h:deriv cut x=0
  · simp [h]
  · have H:=deriv_support h
    rw [actual_FTC (by linarith [H.2]),mul_one]

theorem actual_simplex_normalization:simplexIntegral=1:=by
  unfold simplexIntegral
  simp_rw [inner_simplex]
  exact actual_FTC (by norm_num)

def verticalIntegral:ℝ:=
  ∫x in (0:ℝ)..1,∫y in (0:ℝ)..(1-x),
    ∫φ₁ in (0:ℝ)..(2*π),∫φ₂ in (0:ℝ)..(2*π),∫φ₃ in (0:ℝ)..(2*π),
      verticalDensity x y

theorem actual_vertical_normalization:verticalIntegral=(2*π)^3:=by
  unfold verticalIntegral
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have E(x y:ℝ):2*π*(2*π*(2*π*verticalDensity x y))=(2*π)^3*verticalDensity x y:=by ring
  simp_rw [E,intervalIntegral.integral_const_mul]
  rw [←simplexIntegral,actual_simplex_normalization,mul_one]

/-- The three annular cutoffs cannot all be away from their upper
plateaus on the actual unit simplex. -/
theorem some_plateau (x y:ℝ):
    1/4<x ∨ 1/4<y ∨ 1/4<1-x-y:=by
  by_contra! h
  obtain ⟨hx,hy,hz⟩:=h
  linarith

#print axioms cut_deriv_zero_high
#print axioms actual_simplex_normalization
#print axioms actual_vertical_normalization
end AdS5CFT4.Moduli.CoulombWZ.Angular
