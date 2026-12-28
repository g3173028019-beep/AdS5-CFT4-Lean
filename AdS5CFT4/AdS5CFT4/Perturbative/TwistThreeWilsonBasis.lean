import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Exact Wilson basis for the scalar twist-three SL(2) Baxter difference equation.
Physical input: the planar one-loop length-three Baxter equation of
Kotikov–Lipatov–Rej–Staudacher–Velizhanin arXiv:0704.3586 Eq.(5.2).
Its zero-q3/paired-even-spin radial polynomial will be constructed below.
This leaf derives the difference action, not assuming a hypergeometric theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistThreeWilson
open Complex
set_option linter.unusedSimpArgs false

def basis : ℕ→ℂ→ℂ
  | 0,_=>1
  | n+1,u=>basis n u*(u^2+((n:ℂ)+1/2)^2)

theorem basis_succ (n : ℕ) (u : ℂ) :
    basis (n+1) u=basis n u*(u^2+((n:ℂ)+1/2)^2):=rfl

theorem even (n : ℕ) (u : ℂ) : basis n (-u)=basis n u := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [basis_succ,ih]

theorem shift_plus (n : ℕ) (u : ℂ) :
    basis (n+1) (u+I)-basis (n+1) u =
      -2*((n:ℂ)+1)*((n:ℂ)+1/2-I*u)*basis n u := by
  induction n with
  | zero =>
      simp [basis_succ,basis,Complex.I_sq]
      ring_nf;rw [Complex.I_sq];ring
  | succ n ih =>
      have E : basis (n+1) (u+I)=basis (n+1) u-2*((n:ℂ)+1)*((n:ℂ)+1/2-I*u)*basis n u := by
        linear_combination ih
      rw [basis_succ (n+1) (u+I),basis_succ (n+1) u,E,basis_succ n u]
      push_cast
      ring_nf
      simp only [Complex.I_sq,Complex.I_pow_three,Complex.I_pow_four]
      ring

theorem shift_minus (n : ℕ) (u : ℂ) :
    basis (n+1) (u-I)-basis (n+1) u =
      -2*((n:ℂ)+1)*((n:ℂ)+1/2+I*u)*basis n u := by
  have H:=shift_plus n (-u)
  rw [←even (n+1) (-u+I),show -(-u+I)=u-I by ring,even (n+1) u,even n u] at H
  convert H using 1 <;> ring

/-- Remove the spin-independent part of the physical transfer eigenvalue. -/
def B (f : ℂ→ℂ) (u : ℂ) :=
  (u+I/2)^3*(f (u+I)-f u)+(u-I/2)^3*(f (u-I)-f u)

theorem Bzero (u : ℂ) : B (basis 0) u=0 := by simp [B,basis]

theorem Bbasis (n:ℕ) (u:ℂ) :
    B (basis (n+1)) u =
      u*(4*((n:ℂ)+1)^4*basis n u-4*((n:ℂ)+1)*((n:ℂ)+2)*basis (n+1) u) := by
  rw [B,shift_plus,shift_minus,basis_succ]
  ring_nf
  simp only [Complex.I_sq,Complex.I_pow_three,Complex.I_pow_four]
  ring

theorem Badd (f g : ℂ→ℂ) (u:ℂ) : B (fun x=>f x+g x) u=B f u+B g u := by unfold B;ring
theorem Bscale (c:ℂ) (f:ℂ→ℂ) (u:ℂ) : B (fun x=>c*f x) u=c*B f u := by unfold B;ring

end AdS5CFT4.Perturbative.TwistThreeWilson
#print axioms AdS5CFT4.Perturbative.TwistThreeWilson.Bbasis
