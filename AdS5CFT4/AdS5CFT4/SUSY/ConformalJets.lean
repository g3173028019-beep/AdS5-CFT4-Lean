import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # Actual second derivatives on the regular conformal-block patch
Package a pointwise two-jet together with differentiability in a neighbourhood;
the latter prevents treating Lean's zero-default derivative as a local formula. -/
noncomputable section
namespace AdS5CFT4.SUSY.Blocks
open Filter
open scoped Topology

structure Jet (f : ℂ→ℂ) (x v w : ℂ) : Prop where
  first : HasDerivAt f v x
  second : HasDerivAt (deriv f) w x
  near : ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ f t

theorem Jet.const (c x : ℂ) : Jet (fun _ ↦ c) x 0 0 :=
  ⟨hasDerivAt_const ..,by simpa using (hasDerivAt_const (𝕜:=ℂ) x (0:ℂ)),Eventually.of_forall (fun _ ↦ differentiableAt_const _)⟩

theorem Jet.mul {f g : ℂ→ℂ} {x u v u₂ v₂ : ℂ} (F : Jet f x u u₂) (G : Jet g x v v₂) :
    Jet (fun t ↦ f t*g t) x (u*g x + f x*v)
      (u₂*g x+2*u*v+f x*v₂) := by
  refine ⟨F.first.mul G.first,?_,?_⟩
  · have h:HasDerivAt (fun t ↦ deriv f t*g t + f t*deriv g t)
        (u₂*g x + deriv f x*v + (u*deriv g x + f x*v₂)) x :=
      (F.second.mul G.first).add (F.first.mul G.second)
    rw [F.first.deriv,G.first.deriv] at h
    have eqn : deriv (fun t ↦ f t*g t) =ᶠ[𝓝 x] (fun t ↦ deriv f t*g t+f t*deriv g t) := by
      filter_upwards [F.near,G.near] with t hF hG using deriv_mul hF hG
    apply (h.congr_of_eventuallyEq eqn).congr_deriv; ring
  · filter_upwards [F.near,G.near] with t hF hG using hF.mul hG

theorem Jet.sub {f g : ℂ→ℂ} {x u v u₂ v₂ : ℂ} (F : Jet f x u u₂) (G : Jet g x v v₂) :
    Jet (fun t ↦ f t-g t) x (u-v) (u₂-v₂) := by
  refine ⟨F.first.sub G.first,(F.second.sub G.second).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [F.near,G.near] with t hF hG using deriv_sub hF hG
  · filter_upwards [F.near,G.near] with t hF hG using hF.sub hG

def pref (x y : ℂ) := x*y/(x-y)
def px (x y : ℂ) := -y^2/(x-y)^2
def py (x y : ℂ) := x^2/(x-y)^2
def pxx (x y : ℂ) := 2*y^2/(x-y)^3
def pyy (x y : ℂ) := 2*x^2/(x-y)^3

private theorem pref_first_x {x y : ℂ} (ne : x≠y) : HasDerivAt (fun t ↦ pref t y) (px x y) x := by
  have nz:=sub_ne_zero.mpr ne
  apply (((hasDerivAt_id x).mul_const y).div ((hasDerivAt_id x).sub_const y) nz).congr_deriv
  dsimp [px]; field_simp [nz]; ring

private theorem pref_first_y {x y : ℂ} (ne : x≠y) : HasDerivAt (pref x) (py x y) y := by
  have nz:=sub_ne_zero.mpr ne
  apply (((hasDerivAt_id y).const_mul x).div ((hasDerivAt_id y).const_sub x) nz).congr_deriv
  dsimp [py]; field_simp [nz]; ring

theorem pref_jet_x {x y : ℂ} (ne : x≠y) : Jet (fun t ↦ pref t y) x (px x y) (pxx x y) := by
  have nz:=sub_ne_zero.mpr ne
  have near : ∀ᶠ t in 𝓝 x, t≠y := isOpen_ne.mem_nhds ne
  refine ⟨pref_first_x ne,?_,near.mono (fun t ht ↦ (pref_first_x ht).differentiableAt)⟩
  have h : HasDerivAt (fun t ↦ px t y) (pxx x y) x := by
    apply ((hasDerivAt_const x (-y^2)).div (((hasDerivAt_id x).sub_const y).pow 2) (pow_ne_zero _ nz)).congr_deriv
    dsimp [pxx]; field_simp [nz]; ring
  exact h.congr_of_eventuallyEq (near.mono fun t ht ↦ (pref_first_x ht).deriv)

theorem pref_jet_y {x y : ℂ} (ne : x≠y) : Jet (pref x) y (py x y) (pyy x y) := by
  have nz:=sub_ne_zero.mpr ne
  have near : ∀ᶠ t in 𝓝 y, t≠x := isOpen_ne.mem_nhds ne.symm
  refine ⟨pref_first_y ne,?_,near.mono (fun t ht ↦ (pref_first_y ht.symm).differentiableAt)⟩
  have h : HasDerivAt (py x) (pyy x y) y := by
    apply ((hasDerivAt_const y (x^2)).div (((hasDerivAt_id y).const_sub x).pow 2) (pow_ne_zero _ nz)).congr_deriv
    dsimp [pyy]; field_simp [nz]; ring
  exact h.congr_of_eventuallyEq (near.mono fun t ht ↦ (pref_first_y ht.symm).deriv)

#print axioms pref_jet_x
#print axioms pref_jet_y
end AdS5CFT4.SUSY.Blocks
