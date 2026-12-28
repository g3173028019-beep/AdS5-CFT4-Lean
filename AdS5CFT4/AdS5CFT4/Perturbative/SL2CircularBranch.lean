import AdS5CFT4.Perturbative.SL2CircularString
import Mathlib.Analysis.SpecialFunctions.Arsinh
/-! # True fixed-spin-ratio circular branch at every positive J/√λ

Write x=ω/w, y=κ/w, u=S/J≥0, w=J/T. The classical constraints
and the required fixed ratio follow from the actual geometry, not
an approximation of ρ. Construct the regular branch from a continuous
positive polynomial/rational equation using the intermediate value
theorem. Integer windings obey k u+m=0.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2Circular
open Real Set Penrose

def excessBound (u k m w : ℝ) : ℝ :=
  (m^2+k^2+2*k^2*u)/w^2
def radialEq (u k m w x : ℝ) : ℝ :=
  x^2-1-(m^2+k^2)/w^2-2*k^2*u/(w^2*x)

theorem radial_exists (u k m w : ℝ) (hu : 0≤u) (hw : 0<w) :
    ∃ x : ℝ,1≤x ∧ x≤1+excessBound u k m w ∧ radialEq u k m w x=0 := by
  let a:=excessBound u k m w
  have ha : 0≤a := by dsimp [a,excessBound];positivity
  have H : ContinuousOn (radialEq u k m w) (Icc 1 (1+a)) := by
    have HP : Continuous (fun x : ℝ=>x^2-1-(m^2+k^2)/w^2) :=
      ((continuous_id.pow 2).sub continuous_const).sub continuous_const
    have HD : Continuous (fun x : ℝ=>w^2*x) := continuous_const.mul continuous_id
    exact HP.continuousOn.sub (continuousOn_const.div HD.continuousOn
      (fun x hx=>by
        change w^2*x≠0
        exact mul_ne_zero (pow_ne_zero 2 hw.ne') (by have := hx.1;linarith)))
  have hleft : radialEq u k m w 1≤0 := by
    unfold radialEq
    rw [one_pow,sub_self,zero_sub,mul_one]
    have A : 0≤(m^2+k^2)/w^2 := by positivity
    have B : 0≤2*k^2*u/w^2 := by positivity
    linarith
  have hright : 0≤radialEq u k m w (1+a) := by
    have hx : 0<1+a := by linarith
    have B : 2*k^2*u/(w^2*(1+a))≤2*k^2*u/w^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_nonneg (sq_nonneg w) ha]
    have C : a=(m^2+k^2)/w^2+2*k^2*u/w^2 := by unfold a excessBound;ring
    unfold radialEq
    nlinarith [sq_nonneg a]
  have hI : (1:ℝ)≤1+a := by linarith
  obtain ⟨x,hx,hxe⟩ := intermediate_value_Icc hI H
    (show 0∈Icc (radialEq u k m w 1) (radialEq u k m w (1+a)) from ⟨hleft,hright⟩)
  exact ⟨x,hx.1,hx.2,hxe⟩

def radius (u x : ℝ) := arsinh (sqrt (u/x))
def freq (u k m w x : ℝ) := sqrt (w^2+m^2+2*k^2*u/x)

theorem actual_radius (u x : ℝ) (hu : 0≤u) (hx : 1≤x) :
    sinh (radius u x)^2=u/x := by
  rw [radius,sinh_arsinh,Real.sq_sqrt (div_nonneg hu (by linarith))]

theorem freq_pos (u k m w x : ℝ) (hu : 0≤u) (hw : 0<w) (hx : 1≤x) :
    0<freq u k m w x := by
  unfold freq
  apply sqrt_pos.mpr
  have A : 0≤2*k^2*u/x := div_nonneg (by positivity) (by linarith)
  positivity

theorem omega_constraint (u k m w x : ℝ) (hu : 0≤u) (hw : 0<w) (hx : 1≤x)
    (he : radialEq u k m w x=0) :
    (w*x)^2=(freq u k m w x)^2+k^2 := by
  have hn : x≠0 := by linarith
  rw [freq,Real.sq_sqrt (by have A : 0≤2*k^2*u/x:=div_nonneg (by positivity) (by linarith);positivity)]
  unfold radialEq at he
  field_simp [hw.ne',hn] at he ⊢
  nlinarith

/-- The actual physical closed-string local constraints, with the exact
Noether spin ratio and winding condition at all positive w. -/
theorem physical_branch (u k m w x T φ : ℝ) (hu : 0≤u) (hw : 0<w) (hx : 1≤x)
    (he : radialEq u k m w x=0) (hm : k*u+m=0) :
    spin T (radius u x) (w*x)=u*charge T w ∧
      (global 1 (radius u x) 0 (tauVel φ (freq u k m w x) (w*x) w)
       (sigmaVel φ k m)=0 ∧
      global 1 (radius u x) 0 (tauVel φ (freq u k m w x) (w*x) w)
       (tauVel φ (freq u k m w x) (w*x) w)+
      global 1 (radius u x) 0 (sigmaVel φ k m) (sigmaVel φ k m)=0 ∧
      HasDerivAt (fun ρ=>lag ρ (freq u k m w x) (w*x) w k m) 0 (radius u x)) := by
  have R:=actual_radius u x hu hx
  have hn : x≠0 := by linarith
  constructor
  · unfold spin charge
    rw [R];field_simp [hn]
  apply actual_constraints _ _ _ _ _ _ _ (omega_constraint u k m w x hu hw hx he)
  · rw [R,freq,Real.sq_sqrt (by have A : 0≤2*k^2*u/x:=div_nonneg (by positivity) (by linarith);positivity)]
    ring
  · rw [R]
    field_simp [hn]
    linear_combination w*hm

#print axioms radial_exists
#print axioms physical_branch
end AdS5CFT4.Perturbative.SL2Circular
