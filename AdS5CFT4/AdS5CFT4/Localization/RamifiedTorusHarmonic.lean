import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-! # Trivially embedded Abelian Gukov–Witten surface on a rectangular T⁴
The selected surface is the tangent 23 torus; its Poincaré dual has
normal 01 period one and self-intersection zero. Input the usual
ramified curvature F'=F−2πα δ_D and its *harmonic representative*.
We verify the genuine orthonormal-frame flux/kinetic/wedge contractions
and surface η phase, without claiming a full singular connection or
Maxwell oscillator determinant. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.RamifiedTorus
def curvature (A B a : ℝ) (m n : ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,2*π*((m:ℝ)-a)/A,0,0;
    -(2*π*((m:ℝ)-a)/A),0,0,0;
    0,0,0,2*π*(n:ℝ)/B;
    0,0,-(2*π*(n:ℝ)/B),0]
def action (A B g a : ℝ) (m n : ℤ) : ℝ :=
  A*B/(4*g)*(∑ i : Fin 4, ∑ j : Fin 4, (curvature A B a m n i j)^2)
def wedge (F : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  2*(F 0 1*F 2 3-F 0 2*F 1 3+F 0 3*F 1 2)
def charge (A B a : ℝ) (m n : ℤ) : ℝ :=
  A*B/(8*π^2)*wedge (curvature A B a m n)
def rho (A B : ℝ) : ℝ := B/A
theorem two_periods {A B : ℝ} (hA : 0<A) (hB : 0<B) (a : ℝ) (m n : ℤ) :
    A*curvature A B a m n 0 1=2*π*((m:ℝ)-a) ∧
    B*curvature A B a m n 2 3=2*π*n := by
  simp [curvature];constructor <;> field_simp [hA.ne',hB.ne']
theorem antisymmetric (A B a : ℝ) (m n : ℤ) (i j : Fin 4) :
    curvature A B a m n i j= -curvature A B a m n j i := by
  fin_cases i <;>fin_cases j <;>simp [curvature]
theorem actual_action {A B g : ℝ} (hA : 0<A) (hB : 0<B) (hg : 0<g)
    (a : ℝ) (m n : ℤ) :
    action A B g a m n=2*π^2/g*(rho A B*((m:ℝ)-a)^2+(rho A B)⁻¹*(n:ℝ)^2) := by
  unfold action curvature rho
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.of_apply,Matrix.head_cons,Matrix.tail_cons]
  norm_num
  field_simp [hA.ne',hB.ne',hg.ne']
  ring
theorem actual_charge {A B : ℝ} (hA : 0<A) (hB : 0<B) (a : ℝ) (m n : ℤ) :
    charge A B a m n=((m:ℝ)-a)*(n:ℝ) := by
  unfold charge wedge curvature
  norm_num
  field_simp [hA.ne',hB.ne',pi_ne_zero]
  ring
def weight (d x y a e : ℝ) (m n : ℤ) : ℂ :=
  Complex.exp (((-π*y*(d*((m:ℝ)-a)^2+d⁻¹*(n:ℝ)^2):ℝ):ℂ)+
    2*π*Complex.I*(((x*((m:ℝ)-a)-e)*(n:ℝ):ℝ):ℂ))
theorem weight_physical {A B g : ℝ} (hA : 0<A) (hB : 0<B) (hg : 0<g)
    (θ a e : ℝ) (m n : ℤ) :
    weight (rho A B) (θ/(2*π)) (2*π/g) a e m n =
      Complex.exp (-((action A B g a m n:ℝ):ℂ)+Complex.I*(θ:ℂ)*(charge A B a m n:ℂ)
        -2*π*Complex.I*(e:ℂ)*(n:ℂ)) := by
  unfold weight
  rw [actual_action hA hB hg,actual_charge hA hB]
  push_cast
  congr 1
  field_simp [show (g:ℂ)≠0 by exact_mod_cast hg.ne',show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
  ring
#print axioms actual_action
#print axioms actual_charge
#print axioms weight_physical
end AdS5CFT4.Localization.RamifiedTorus
