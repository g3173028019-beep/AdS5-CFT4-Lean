import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Tactic

/-! Proper-time orbital kernel for the physical four-dimensional
constant magnetic background. Two coordinates are magnetized; the
remaining pair is free. The centered radial kernel is a true solution
of the magnetic heat PDE, with frequency fixed by the diamagnetic
term rather than assigned oscillator energies. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real MeasureTheory Set Filter
open scoped Topology

def amp (B s : ℝ) := B/(4*π*sinh (B*s))
def width (B s : ℝ) := B*cosh (B*s)/(4*sinh (B*s))
def mkernel (B s x y : ℝ) := amp B s * exp (-(width B s)*(x^2+y^2))

theorem amp_width {B s : ℝ} (hb : 0<B) (hs : 0<s) :
    0<amp B s ∧ 0<width B s ∧
    HasDerivAt (amp B) (-4*(width B s)*(amp B s)) s ∧
    HasDerivAt (width B) (B^2/4-4*(width B s)^2) s := by
  have hh := Real.sinh_pos_iff.mpr (mul_pos hb hs)
  have hc := Real.cosh_pos (B*s)
  have hi := Real.cosh_sq_sub_sinh_sq (B*s)
  unfold amp width
  refine ⟨by positivity,by positivity,?_,?_⟩
  · convert (show HasDerivAt (fun t:ℝ↦B/(4*π*sinh (B*t))) _ s from
      (hasDerivAt_const s B).div ((hasDerivAt_const s (4*π)).mul
        ((hasDerivAt_const s B).mul (hasDerivAt_id s)).sinh) (by positivity)) using 1
    all_goals first | rfl | (simp only [Pi.mul_apply,id_eq]; field_simp <;> ring)
  · convert (show HasDerivAt (fun t:ℝ↦B*cosh (B*t)/(4*sinh (B*t))) _ s from
      ((hasDerivAt_const s B).mul ((hasDerivAt_const s B).mul (hasDerivAt_id s)).cosh).div
      ((hasDerivAt_const s 4).mul ((hasDerivAt_const s B).mul (hasDerivAt_id s)).sinh)
      (by positivity)) using 1
    all_goals first | rfl | (simp only [Pi.mul_apply,id_eq]; field_simp <;> ring)
    rfl

private theorem gauss_x (a k x y : ℝ) :
    HasDerivAt (fun x:ℝ↦a*exp (-k*(x^2+y^2))) ((-2*k*x)*(a*exp (-k*(x^2+y^2)))) x := by
  convert (show HasDerivAt (fun x:ℝ↦a*exp (-k*(x^2+y^2))) _ x from
    (hasDerivAt_const x a).mul (((hasDerivAt_const x (-k)).mul
      (((hasDerivAt_id x).pow 2).add_const (y^2))).exp)) using 1
  dsimp <;> ring

private theorem gauss_xx (a k x y : ℝ) :
    deriv (deriv (fun x:ℝ↦a*exp (-k*(x^2+y^2)))) x=
      (-2*k+4*k^2*x^2)*(a*exp (-k*(x^2+y^2))) := by
  have e : deriv (fun x:ℝ↦a*exp (-k*(x^2+y^2))) =
      fun x↦(-2*k*x)*(a*exp (-k*(x^2+y^2))) := funext (fun _↦(gauss_x ..).deriv)
  rw [e]
  have h := ((show HasDerivAt (fun v:ℝ↦-2*k*v) (-2*k) x by simpa using (hasDerivAt_id x).const_mul (-2*k)).mul (gauss_x a k x y)).deriv
  convert h using 1 <;> ring

/-- Expansion of the covariant Laplacian on a real test function in
symmetric gauge: ℜ Δ_B=Δ−B²r²/4, ℑ Δ_B=B(y∂x−x∂y). -/
def magneticLaplacian (B : ℝ) (f : ℝ→ℝ→ℝ) (x y : ℝ) : ℂ :=
  (deriv (deriv (fun u↦f u y)) x+deriv (deriv (f x)) y-
    B^2*(x^2+y^2)/4*f x y:ℝ) +
  Complex.I*(B*(y*deriv (fun u↦f u y) x-x*deriv (f x) y):ℝ)

theorem centered_heat_PDE {B s : ℝ} (hb : 0<B) (hs : 0<s) (x y : ℝ) :
    Complex.ofReal (deriv (fun t↦mkernel B t x y) s)=magneticLaplacian B (mkernel B s) x y := by
  obtain ⟨_,_,a,k⟩ := amp_width hb hs
  have t := a.mul ((k.neg.mul_const (x^2+y^2)).exp)
  have fy : mkernel B s x=fun v↦amp B s*exp (-(width B s)*(v^2+x^2)) := by
    funext v; simp only [mkernel,add_comm (x^2)]
  have dt : deriv (fun t↦mkernel B t x y) s = _ := t.deriv
  rw [dt,magneticLaplacian,fy]
  unfold mkernel
  rw [gauss_xx,gauss_xx,(gauss_x ..).deriv,(gauss_x ..).deriv]
  simp only [Pi.neg_apply,add_comm (y^2) (x^2)]
  push_cast <;> ring

def freePair (s : ℝ) : ℝ :=
  (∫ p : ℝ, ∫ q : ℝ, exp (-s*p^2)*exp (-s*q^2))/(2*π)^2

theorem freePair_value {s : ℝ} (hs : 0<s) : freePair s=1/(4*π*s) := by
  simp only [freePair,integral_const_mul,integral_mul_const,integral_gaussian]
  rw [←sq,Real.sq_sqrt (by positivity)]
  field_simp <;> ring

def orbitalTrace (B s : ℝ) := mkernel B s 0 0 * freePair s

theorem four_dimensional_heat {B s : ℝ} (hb : 0<B) (hs : 0<s) :
    orbitalTrace B s=1/(4*π*s)^2*((B*s)/sinh (B*s)) := by
  simp [orbitalTrace,mkernel,amp,freePair_value hs]
  field_simp <;> ring

#print axioms centered_heat_PDE
#print axioms four_dimensional_heat
end AdS5CFT4.Moduli.Schwinger
