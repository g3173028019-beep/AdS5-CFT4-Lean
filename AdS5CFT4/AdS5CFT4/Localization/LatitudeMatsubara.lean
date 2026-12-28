import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
/-! # Bosonic and fermionic Matsubara spectral measures
Derive both hyperbolic partial fractions from the complex cotangent theorem.
No digamma integral or quantum phase-sum identity is an axiom. -/
open Real Filter Set
open scoped Topology UpperHalfPlane
noncomputable section
namespace AdS5CFT4.Localization.LatitudeMatsubara
def mode (s p : ℝ) (n : ℕ) := 1/(p^2+((n:ℝ)+s)^2)

theorem boson {p : ℝ} (h : 0<p) :
    HasSum (mode 1 p) ((π*coth (π*p)-1/p)/(2*p)) := by
  let w : ℂ := (p:ℂ)*Complex.I
  have Z : w ∈ Complex.integerComplement := UpperHalfPlane.coe_mem_integerComplement
    ⟨w,by simp [w,h]⟩
  have S := (summable_cotTerm Z).hasSum
  change HasSum (cotTerm w) (∑' n : ℕ, (1/(w-(n+1))+1/(w+(n+1)))) at S
  rw [←cot_series_rep' Z] at S
  have I := (Complex.hasSum_im S).mul_left (-1/(2*p))
  have E (n : ℕ) : -1/(2*p)*(cotTerm w n).im=mode 1 p n := by
    simp [cotTerm,w,Complex.inv_im,Complex.normSq_apply,one_div,mode]
    field_simp [h.ne'] <;> ring
  rw [funext E] at I
  convert I using 1
  rw [show (π:ℂ)*w=((π*p:ℝ):ℂ)*Complex.I by push_cast;unfold w;ring,
    Complex.cot_mul_I,←Complex.ofReal_coth]
  simp [w,one_div,Complex.inv_im,Complex.normSq_apply]
  field_simp [h.ne'] <;> ring_nf
  rw [←Complex.ofReal_mul,←Complex.ofReal_coth,Complex.ofReal_re]

theorem double {x : ℝ} (h : 0<x) : tanh x=2*coth (2*x)-coth x := by
  simp only [Real.tanh_eq_sinh_div_cosh,Real.coth_eq_cosh_div_sinh,Real.sinh_two_mul,Real.cosh_two_mul]
  field_simp [(Real.sinh_pos_iff.mpr h).ne',(Real.cosh_pos x).ne'] <;> ring

theorem fermion {p : ℝ} (hp : 0<p) : HasSum (mode (1/2) p) (π*tanh (π*p)/(2*p)) := by
  let f := mode 1 (2*p)
  have F := boson (p:=2*p) (by positivity)
  have F2 : Summable fun n : ℕ ↦ f (2*n) := F.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have O := (boson hp).mul_left (1/4:ℝ)
  have OE : ∀ n : ℕ, (1/4:ℝ)*mode 1 p n=f (2*n+1) := by
    intro n;dsimp [f,mode];push_cast;field_simp <;> ring
  rw [funext OE] at O
  have ALL := F2.hasSum.even_add_odd (f:=f) O
  have A := ALL.unique F
  have X := F2.hasSum.mul_left (4:ℝ)
  have XE : ∀ n : ℕ, 4*f (2*n)=mode (1/2) p n := by
    intro n;dsimp [f,mode];push_cast;field_simp <;> ring
  rw [funext XE] at X
  convert X using 1
  rw [double (mul_pos Real.pi_pos hp)]
  rw [show π*(2*p)=2*(π*p) by ring] at A
  rw [show (∑' n : ℕ,f (2*n))=(π*coth (2*(π*p))-1/(2*p))/(2*(2*p))-(1/4)*((π*coth (π*p)-1/p)/(2*p)) by linarith only [A]]
  field_simp [hp.ne'];ring

#print axioms fermion
end AdS5CFT4.Localization.LatitudeMatsubara



