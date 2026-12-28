import AdS5CFT4.Localization.UnequalDefectAnglePull
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Actual analytic jets of the polynomial pullback away from w=0.
This is the genuine quadratic angular chart, not an assigned
recurrence for the desired hypergeometric coefficients. -/
noncomputable section
open Polynomial Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.UnequalDefect

def xp(w:ℝ):ℝ:=(1-w⁻¹^2)/4
def xpp(w:ℝ):ℝ:=(1/2)*w⁻¹^3

lemma xOf_jet {w:ℝ}(W:w≠0):HasDerivAt xOf (xp w) w:=by
  have I:HasDerivAt (fun t:ℝ=>t) 1 w:=hasDerivAt_id _
  have J:=((I.add_const 2).add (I.inv W)).div_const 4
  convert J using 1
  · rfl
  · unfold xp;simp only [Nat.cast_ofNat,mul_one,neg_div,one_div,inv_pow]
    ring

lemma xp_jet {w:ℝ}(W:w≠0):HasDerivAt xp (xpp w) w:=by
  have I:HasDerivAt (fun t:ℝ=>t) 1 w:=hasDerivAt_id _
  have J:=(((I.inv W).pow 2).const_sub 1).div_const 4
  convert J using 1
  · rfl
  · unfold xpp
    simp only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,Pi.inv_apply]
    field_simp [W];ring

lemma power_jet(s:ℕ){w:ℝ}(W:w≠0):
    HasDerivAt (fun t:ℝ↦ t^s) (w^s*((s:ℝ)/w)) w:=by
  have H:HasDerivAt (fun t:ℝ=>t) 1 w:=hasDerivAt_id _
  convert H.pow s using 1
  cases s with
  | zero=>simp
  | succ s=>simp only [Nat.cast_succ,Nat.add_one_sub_one,pow_succ,mul_one];field_simp [W] <;> ring

def g0(s:ℕ)(w:ℝ):ℝ:=(angGPoly s).eval (xOf w)
def g1(s:ℕ)(w:ℝ):ℝ:=(angGPoly s).derivative.eval (xOf w)
def g2(s:ℕ)(w:ℝ):ℝ:=(angGPoly s).derivative.derivative.eval (xOf w)
def pulledFirst(s:ℕ)(w:ℝ):ℝ:= w^s*((s:ℝ)/w*g0 s w+g1 s w*xp w)
def pulledSecond(s:ℕ)(w:ℝ):ℝ:=
    w^s*((s:ℝ)*(s-1)/w^2*g0 s w+
      (2*(s:ℝ)/w*xp w+xpp w)*g1 s w+(xp w)^2*g2 s w)

lemma g0_jet(s:ℕ){w:ℝ}(W:w≠0):HasDerivAt (g0 s) (g1 s w*xp w) w:=
  ((angGPoly s).hasDerivAt (xOf w)).comp w (xOf_jet W)
lemma g1_jet(s:ℕ){w:ℝ}(W:w≠0):HasDerivAt (g1 s) (g2 s w*xp w) w:=
  ((angGPoly s).derivative.hasDerivAt (xOf w)).comp w (xOf_jet W)

theorem pull_first(s:ℕ){w:ℝ}(W:w≠0):
    (pull s).derivative.eval w=pulledFirst s w:=by
  have E:(fun t:ℝ=>t^s*g0 s t)=ᶠ[𝓝 w](fun t=>(pull s).eval t):=by
    filter_upwards [isOpen_ne.mem_nhds W] with t T
    exact (pull_eval s T).symm
  have F:=((power_jet s W).mul (g0_jet s W)).congr_of_eventuallyEq E.symm
  rw [((pull s).hasDerivAt w).unique F]
  unfold pulledFirst
  ring

theorem pull_second(s:ℕ){w:ℝ}(W:w≠0):
    (pull s).derivative.derivative.eval w=pulledSecond s w:=by
  have I:HasDerivAt (fun t:ℝ=>t) 1 w:=hasDerivAt_id _
  have K:HasDerivAt (fun t:ℝ=>(s:ℝ)/t) (-(s:ℝ)/w^2) w:=by
    convert (I.inv W).const_mul (s:ℝ) using 1
    · funext t;rw [div_eq_mul_inv,Pi.inv_apply]
    · ring
  have J:= (power_jet s W).mul
    ((K.mul (g0_jet s W)).add ((g1_jet s W).mul (xp_jet W)))
  have E:pulledFirst s=ᶠ[𝓝 w](fun t=>(pull s).derivative.eval t):=by
    filter_upwards [isOpen_ne.mem_nhds W] with t T
    exact (pull_first s T).symm
  have H:HasDerivAt (pulledFirst s) (pulledSecond s w) w:=by
    convert J using 1
    · rfl
    · unfold pulledSecond
      simp only [Pi.add_apply,Pi.mul_apply]
      field_simp [W]
      ring
  exact ((pull s).derivative.hasDerivAt w).unique (H.congr_of_eventuallyEq E.symm)

#print axioms pull_first
#print axioms pull_second
end AdS5CFT4.Localization.UnequalDefect
