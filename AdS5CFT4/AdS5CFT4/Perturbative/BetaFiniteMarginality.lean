import AdS5CFT4.Perturbative.BetaSUColor
import AdS5CFT4.Perturbative.BetaOneImpurity
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The actual real-beta one-loop marginal-coupling condition

Physical input: the one-loop N=1 wavefunction pole is proportional to
the superpotential Yukawa color norm squared minus its gauge contribution;
in the normalization h=g of undeformed N=4 SYM those contributions cancel.
Compare Kuzenko–McArthur hep-th/0703126 (3.1),(3.2). We calculate the
deformed finite-rank color ratio from the projected cubic tensor, not
using the claimed condition as an input. No higher-loop finiteness claim.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BetaFinite
open Matrix
open AdjointBox (M K)
open scoped ComplexConjugate
variable {N : ℕ}

def ratio (N : ℕ) (β : ℝ) : ℝ := 1-4*Real.sin (Real.pi*β)^2/(N:ℝ)^2

theorem phase_diff (β : ℝ) : (1-Beta.realBeta β)*conj (1-Beta.realBeta β) =
    (4*Real.sin (Real.pi*β)^2:ℝ) := by
  rw [map_sub,map_one]
  have E := Beta.real_beta_unit β
  linear_combination Beta.real_beta_energy β + E

theorem real_beta_color (A : M N) (hA : A.trace=0) (hN : 0<N) (β : ℝ) :
    hs2 (physicalQ (Beta.realBeta β) A) =
      (2*(N:ℂ))*(ratio N β:ℝ)*hs2 A := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  rw [finite_color _ A hA hN,Beta.real_beta_unit,phase_diff]
  unfold ratio
  push_cast
  field_simp
  ring

theorem undeformed_color (A : M N) (hA : A.trace=0) (hN : 0<N) :
    hs2 (physicalQ 1 A)=2*(N:ℂ)*hs2 A := by
  rw [finite_color _ A hA hN]
  simp only [map_one,mul_one,sub_self,map_zero,mul_zero,sub_zero]
  ring

/-- Squared chiral and gauge couplings denote their physical positive
norms; the common scalar loop pole coefficient is immaterial to its zero. -/
def wavePole (β h2 g2 : ℝ) (A : M N) :=
  (h2:ℂ)*hs2 (physicalQ (Beta.realBeta β) A)-(g2:ℂ)*hs2 (physicalQ 1 A)

theorem wavepole_factor (A : M N) (hA : A.trace=0) (hN : 0<N) (β h2 g2 : ℝ) :
    wavePole β h2 g2 A = 2*(N:ℂ)*((h2*ratio N β-g2:ℝ):ℂ)*hs2 A := by
  rw [wavePole,real_beta_color A hA hN,undeformed_color A hA hN]
  push_cast
  ring

theorem one_loop_finiteness (A : M N) (hA : A.trace=0) (hN : 0<N) (h0 : A≠0)
    (β h2 g2 : ℝ) :
    wavePole β h2 g2 A=0 ↔ h2*(1-4*Real.sin (Real.pi*β)^2/(N:ℝ)^2)=g2 := by
  have hn : (N:ℂ)≠0:=by exact_mod_cast hN.ne'
  have ha : hs2 A≠0 := by
    intro H
    have V : hs2 A=((∑ ij : Fin N × Fin N, Complex.normSq (vec A ij):ℝ):ℂ) := by
      rw [←vec_hs2,dotProduct]
      push_cast
      apply Finset.sum_congr rfl
      intro ij _
      exact Complex.mul_conj _
    have Z : (∑ ij : Fin N × Fin N,Complex.normSq (vec A ij))=0 := by
      exact_mod_cast V.symm.trans H
    apply h0
    ext i j
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun ij _=>Complex.normSq_nonneg (vec A ij))).mp Z (i,j) (Finset.mem_univ _))
  rw [wavepole_factor A hA hN]
  have hcoef : (2:ℂ)*(N:ℂ)≠0 := mul_ne_zero (by norm_num) hn
  change 2*(N:ℂ)*((h2*ratio N β-g2:ℝ):ℂ)*hs2 A=0 ↔ h2*ratio N β=g2
  constructor
  · intro H
    have Z : ((h2*ratio N β-g2:ℝ):ℂ)=0 := (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right ha)).resolve_left hcoef
    have Z0 : h2*ratio N β-g2=0 := by exact_mod_cast Z
    exact sub_eq_zero.mp Z0
  · intro H
    rw [H,sub_self,Complex.ofReal_zero,mul_zero,zero_mul]

theorem ratio_pos (hN : 3≤N) (β : ℝ) : 0<ratio N β := by
  unfold ratio
  have n : (3:ℝ)≤N:=by exact_mod_cast hN
  have ss : Real.sin (Real.pi*β)^2≤1 := by
    have H:=Real.sin_sq_add_cos_sq (Real.pi*β)
    nlinarith [sq_nonneg (Real.cos (Real.pi*β))]
  have D : (0:ℝ)<(N:ℝ)^2 := by positivity
  apply sub_pos.mpr
  apply (div_lt_one D).mpr
  nlinarith

theorem unique_tuning (hN : 3≤N) (β h2 g2 : ℝ) :
    h2*ratio N β=g2 ↔ h2=g2/ratio N β :=
  (eq_div_iff (ratio_pos hN β).ne').symm

theorem rank_two_degeneracy : ratio 2 (1/2)=0 := by
  unfold ratio
  rw [show Real.pi*(1/2:ℝ)=Real.pi/2 by ring,Real.sin_pi_div_two]
  norm_num

#print axioms real_beta_color
#print axioms one_loop_finiteness
#print axioms unique_tuning
#print axioms rank_two_degeneracy
end AdS5CFT4.Perturbative.BetaFinite
