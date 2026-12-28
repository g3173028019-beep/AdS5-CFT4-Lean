import AdS5CFT4.Localization.CartanCameronMartin
import AdS5CFT4.Localization.MinusculeMagnet
/-! # Starting before the θ shift of the original magnetic Cartan
The electric source is NOT inserted by hand on the magnetic side.
The original raw magnetic integrand consists of a real Witten tilt,
a magnetic classical constant, and a purely imaginary shift of the
north/south conjugate roots. Only after translating the whole finite
Gaussian and resolving its Hermite modes does the real electric character
arise. This is the selected normalized localized m=0 observable,
not a construction of the continuum QFT. -/
open Finset Real MeasureTheory
open scoped BigOperators UpperHalfPlane MatrixGroups
noncomputable section
namespace AdS5CFT4.Localization.MagneticUnshifted
open MagneticAlternant MagneticMehta MinusculeMagnet

def h {N : ℕ} (B : cartan N) (z : ℂ) := fun i ↦z.re*B i
def rho {N : ℕ} (B : cartan N) (z : ℂ) (x : cartan N) := exp ((∑i,(z.im*B i)^2/2)+(∑i,h B z i*x i))*
  Complex.normSq (A B ((z.im:ℂ)*Complex.I) x)
def raw {N : ℕ} (B : cartan N) (z : ℂ) := ∫x,rho B z x ∂gaussianCartan N

theorem shifted {N : ℕ} (B : cartan N) (z : ℂ) (x : cartan N) :
    A B ((z.im:ℂ)*Complex.I) (x+h B z)=A B z x := by
  unfold A
  apply congrArg (fun a : Fin N→ℂ ↦(Matrix.vandermonde a).det);funext i
  simp only [Pi.add_apply,h,Complex.ofReal_add,Complex.ofReal_mul]
  conv_rhs => rw [←Complex.re_add_im z]
  ring

theorem complete {N : ℕ} (B : cartan N) (z : ℂ) : raw B z=unscreened B z := by
  unfold raw;simp only [rho,exp_add,mul_assoc];rw [integral_const_mul]
  rw [CartanCameronMartin.translate (h B z) (fun x ↦Complex.normSq (A B ((z.im:ℂ)*Complex.I) x))]
  simp_rw [shifted];unfold unscreened weight
  rw [←mul_assoc,←exp_add,←sum_add_distrib];congr 2
  apply sum_congr rfl;intro i _;unfold h
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring

def original (N k : ℕ) (τ : ℍ) := (∑s∈(univ : Finset (Fin N)).powersetCard k,raw (MinusculeMagnet.B s) (z τ))/partition N/(N.choose k:ℝ)
theorem from_original (N k : ℕ) (τ : ℍ) : original N k τ=E N k (ModularGroup.S • τ) := by
  unfold original;simp_rw [complete];exact genuine_S N k τ

#print axioms complete
#print axioms from_original
end AdS5CFT4.Localization.MagneticUnshifted
