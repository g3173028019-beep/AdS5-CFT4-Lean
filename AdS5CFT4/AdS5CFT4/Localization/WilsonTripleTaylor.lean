import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Minimal unchanged pure real-analysis extraction from OneBoxDoubleScaleTaylor, with no instanton dependencies.
Elementary actual divided second remainder and a uniform majorant
from two ordinary real derivatives. This is used for both small
coupling parameters simultaneously, not an exchange of fixed-source limits.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonTripleTaylor

def divRemainder (f f1 : ℝ→ℝ) (s : ℝ) := (f s-f 0-s*f1 0)/s^2

theorem remainder_bound {f f1 f2 : ℝ→ℝ} {C s : ℝ}
    (C0 : 0≤C) (S : |s|≤1)
    (d1 : ∀ z,HasDerivAt f (f1 z) z) (d2 : ∀ z,HasDerivAt f1 (f2 z) z)
    (B : ∀ z, |z|≤1 → |f2 z|≤C) :
    |divRemainder f f1 s|≤C := by
  by_cases H:s=0
  · simp [divRemainder,H,C0]
  let I := Icc (-|s|) |s|
  have T : Convex ℝ I := convex_Icc _ _
  have Z : (0:ℝ)∈I := by dsimp [I];constructor <;> linarith [abs_nonneg s]
  have X : s∈I := ⟨neg_abs_le s,le_abs_self s⟩
  have A(z : ℝ)(h : z∈I) : |f1 z-f1 0|≤C*|s| := by
    have V:=T.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦(d2 z).hasDerivWithinAt)
      (fun z R ↦ by simpa only [Real.norm_eq_abs] using B z ((abs_le.mpr R).trans S)) Z h
    rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at V
    exact V.trans (mul_le_mul_of_nonneg_left (abs_le.mpr h) C0)
  let g := fun z : ℝ ↦ f z-f 0-z*f1 0
  have G(z : ℝ):HasDerivAt g (f1 z-f1 0) z := by
    have K:=((d1 z).sub_const (f 0)).fun_sub ((hasDerivAt_id' z).mul_const (f1 0))
    simpa [g] using K
  have K:=T.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦(G z).hasDerivWithinAt)
    (fun z R ↦by simpa only [Real.norm_eq_abs] using A z R) Z X
  simp only [g,sub_self,zero_mul,sub_zero,Real.norm_eq_abs] at K
  unfold divRemainder
  rw [abs_div,abs_of_nonneg (sq_nonneg s)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero H)).mpr
  have E : (C*|s|)*|s|=C*s^2 := by rw [←sq_abs s,pow_two];ring
  rw [E] at K
  exact K

theorem remainder_limit {f f1 f2 : ℝ→ℝ}
    (d1 : ∀ z,HasDerivAt f (f1 z) z) (d2 : HasDerivAt f1 (f2 0) 0) :
    Tendsto (divRemainder f f1) (𝓝[≠] (0:ℝ)) (𝓝 (f2 0/2)) := by
  let g:=fun z : ℝ ↦ f z-f 0-z*f1 0
  have G(z : ℝ):HasDerivAt g (f1 z-f1 0) z := by
    have K:=((d1 z).sub_const (f 0)).fun_sub ((hasDerivAt_id' z).mul_const (f1 0))
    simpa [g] using K
  have J:=d2.tendsto_slope_zero.div_const (2:ℝ)
  unfold divRemainder
  apply HasDerivAt.lhopital_zero_nhdsNE (f':=fun z↦f1 z-f1 0) (g':=fun z:ℝ↦2*z)
  · exact Eventually.of_forall G
  · exact Eventually.of_forall (fun z↦by convert (hasDerivAt_id' z).pow 2 using 1;simp)
  · filter_upwards [self_mem_nhdsWithin] with z H
    exact mul_ne_zero (by norm_num) H
  · have D: g 0=0 := by simp [g]
    simpa only [D] using (G 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  · have C : Continuous (fun z : ℝ ↦ z^2) := by fun_prop
    simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  · apply J.congr'
    filter_upwards with z
    simp [slope,div_eq_inv_mul,zero_add]
    ring

#print axioms remainder_bound
#print axioms remainder_limit
end AdS5CFT4.Localization.WilsonTripleTaylor
