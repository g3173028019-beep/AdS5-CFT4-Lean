import AdS5CFT4.Moduli.D3UniformShellRayleigh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Match the true metric kinetic measure to the regular Bessel norm.
Both physical radial patches pull back to Q R² x dx with the corresponding
rescaled profile, including the exterior change of orientation.
The same actual coordinate jets ensure shell flux matching is a genuine
derivative condition when the profiles extend differentiably to x=1.
-/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell
open MeasureTheory Set Real
open scoped Interval

def shellNormDensity (Q R : ℝ) (f : ℝ→ℝ) (r : ℝ) : ℝ :=
    radialWarp Q R r*r^5*(f r)^2

theorem norm_inner_pullback {R : ℝ} (Rp : 0 < R) (Q : ℝ) (u : ℝ→ℝ)
    {x : ℝ} (xp : 0 < x) (x1 : x≤1) :
    R*shellNormDensity Q R (insideProfile R u) (R*x)=Q*R^2*x*u x^2 := by
  unfold shellNormDensity
  rw [inside_warp _ _ _ (by nlinarith [mul_nonneg Rp.le (sub_nonneg.mpr x1)])]
  unfold insideProfile inReduced
  rw [mul_div_cancel_left₀ x Rp.ne']
  field_simp [Rp.ne',xp.ne'] <;>ring

theorem norm_outer_pullback {R : ℝ} (Rp : 0 < R) (Q : ℝ) (u : ℝ→ℝ)
    {x : ℝ} (xp : 0 < x) (x1 : x≤1) :
    (R/x^2)*shellNormDensity Q R (exteriorProfile R u) (R/x)=Q*R^2*x*u x^2 := by
  unfold shellNormDensity
  rw [outside_warp _ _ _ ((le_div_iff₀ xp).mpr (by nlinarith [mul_nonneg Rp.le (sub_nonneg.mpr x1)]))]
  unfold exteriorProfile outReduced
  have E : R/(R/x)=x := by field_simp [Rp.ne',xp.ne']
  rw [E]
  field_simp [Rp.ne',xp.ne'] <;>ring

theorem actual_inner_interface {R : ℝ} (Rp : 0 < R) (u du : ℝ→ℝ)
    (h : HasDerivAt u (du 1) 1) :
    HasDerivAt (insideProfile R u) ((du 1-2*u 1)/R) R := by
  have h' : HasDerivAt u (du (R/R)) (R/R) := by simpa [Rp.ne'] using h
  rw [←(inside_shell_values Rp u du).2]
  exact inside_first Rp Rp h'

theorem actual_outer_interface {R : ℝ} (Rp : 0 < R) (u du : ℝ→ℝ)
    (h : HasDerivAt u (du 1) 1) :
    HasDerivAt (exteriorProfile R u) (-(du 1+2*u 1)/R) R := by
  have h' : HasDerivAt u (du (R/R)) (R/R) := by simpa [Rp.ne'] using h
  rw [←(outside_shell_values Rp u du).2]
  exact exterior_first Rp h'

theorem physical_norm_inner_cut {R ε : ℝ} (Rp : 0 < R) (ep : 0 < ε) (e1 : ε≤1)
    (Q : ℝ) (u : ℝ→ℝ) :
    (∫ r in (R*ε)..R,shellNormDensity Q R (insideProfile R u) r) =
      Q*R^2*∫ x in ε..1,x*u x^2 := by
  have Rw:=intervalIntegral.integral_comp_mul_left (a:=ε) (b:=1)
    (shellNormDensity Q R (insideProfile R u)) Rp.ne'
  simp only [mul_one,smul_eq_mul] at Rw
  have H : (∫ x in ε..1,R*shellNormDensity Q R (insideProfile R u) (R*x)) =
      ∫ x in ε..1,Q*R^2*(x*u x^2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le e1] at hx
    change R*shellNormDensity Q R (insideProfile R u) (R*x)=Q*R^2*(x*u x^2)
    rw [norm_inner_pullback Rp _ _ (ep.trans_le hx.1) hx.2]
    ring
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  change (∫ x in ε..1,shellNormDensity Q R (insideProfile R u) (R*x)) = _ at Rw
  rw [Rw] at H
  simpa [Rp.ne',mul_assoc] using H

/-- Actual outside change of variables on any positive finite cutoff,
using the real inverse-radius derivative and reversed limits. -/
theorem physical_norm_outer_cut {R ε : ℝ} (Rp : 0 < R) (ep : 0 < ε) (e1 : ε≤1)
    (Q : ℝ) (u : ℝ→ℝ) (uc : ContinuousOn u (Icc 0 1)) :
    (∫ r in R..(R/ε),shellNormDensity Q R (exteriorProfile R u) r) =
      Q*R^2*∫ x in ε..1,x*u x^2 := by
  let f := shellNormDensity Q R (exteriorProfile R u)
  have Hp : R≤R/ε := (le_div_iff₀ ep).mpr (by nlinarith [mul_nonneg Rp.le (sub_nonneg.mpr e1)])
  have hc : ContinuousOn f (uIcc (R/ε) R) := by
    rw [uIcc_comm,uIcc_of_le Hp]
    have N : ∀ r∈Icc R (R/ε),r≠0 := fun r hr ↦ (Rp.trans_le hr.1).ne'
    have cr : ContinuousOn (fun r : ℝ ↦ R/r) (Icc R (R/ε)) :=
      continuousOn_const.div continuous_id.continuousOn N
    have cm : MapsTo (fun r : ℝ ↦ R/r) (Icc R (R/ε)) (Icc 0 1) := by
      intro r hr;exact ⟨div_nonneg Rp.le (Rp.trans_le hr.1).le,
        (div_le_one (Rp.trans_le hr.1)).mpr hr.1⟩
    have uC := uc.comp cr cm
    have exC : ContinuousOn (exteriorProfile R u) (Icc R (R/ε)) := by
      unfold exteriorProfile outReduced
      exact (cr.pow 2).mul uC
    have warpC : ContinuousOn (radialWarp Q R) (Icc R (R/ε)) := by
      have D : Continuous (fun r : ℝ ↦ (max R r)^4) := by fun_prop
      exact continuousOn_const.div D.continuousOn
        (fun r hr ↦ pow_ne_zero 4 (Rp.trans_le (le_max_left _ _)).ne')
    unfold f shellNormDensity
    exact (warpC.mul (continuous_id.pow 5).continuousOn).mul (exC.pow 2)
  have D : ContinuousOn (fun x : ℝ ↦ -R/x^2) (uIcc ε 1) := by
    rw [uIcc_of_le e1]
    exact continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun x hx ↦ pow_ne_zero 2 (ep.trans_le hx.1).ne')
  have im : (fun x : ℝ ↦ R/x) '' uIcc ε 1 ⊆ uIcc (R/ε) R := by
    rintro _ ⟨x,hx,rfl⟩
    rw [uIcc_of_le e1] at hx
    rw [uIcc_comm,uIcc_of_le Hp]
    exact ⟨(le_div_iff₀ (ep.trans_le hx.1)).mpr
        (by nlinarith [mul_nonneg Rp.le (sub_nonneg.mpr hx.2)]),
      div_le_div_of_nonneg_left Rp.le ep hx.1⟩
  have H:=intervalIntegral.integral_comp_mul_deriv' 
    (f:=fun x : ℝ ↦ R/x) (f':=fun x : ℝ ↦ -R/x^2) (g:=f)
    (fun x hx ↦ inverse_radius_jet R (ep.trans_le ((uIcc_of_le e1) ▸ hx).1).ne') D
    (hc.mono im)
  have E : (∫ t in ε..1,f (R/t)*(-R/t^2)) =
      ∫ t in ε..1,-(Q*R^2*(t*u t^2)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le e1] at hx
    have W := norm_outer_pullback Rp Q u (ep.trans_le hx.1) hx.2
    change (R/x^2)*f (R/x) = _ at W
    calc
      _ = -((R/x^2)*f (R/x)) := by ring
      _ = _ := by rw [W];ring
  simp only [div_one] at H
  change (∫ x in ε..1,f (R/x)*(-R/x^2)) = _ at H
  rw [E,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at H
  rw [intervalIntegral.integral_symm R] at H
  exact neg_inj.mp H.symm

#print axioms norm_inner_pullback
#print axioms norm_outer_pullback
#print axioms actual_inner_interface
#print axioms physical_norm_outer_cut
end AdS5CFT4.Moduli.UniformShell
