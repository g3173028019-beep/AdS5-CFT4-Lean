import AdS5CFT4.Perturbative.QuarticAdjointPhysical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Four-loop nonplanar cusp readout from the measured color invariant

Henn–Korchemsky–Mistlberger arXiv:1911.10174, (2.5),(6.1),(6.3),(6.5).
The genuine four-loop graph coefficients of C_A^4 and d_A d_A/N_A
are external dynamical inputs, distinct from the finite-color proof.
The highest-transcendental-weight components of (6.3) are respectively
−313π⁶/90720−ζ(3)²/16 and −31π⁶/7560−3ζ(3)²/2. Derive the
finite-rank vs planar correction using the actual normalized invariant.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.QuarticAdjoint
open Matrix AdjointBox
open scoped BigOperators
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem loop_rotate (A B C D : M N) : loop A B C D=loop B C D A := by
  unfold loop
  rw [Matrix.mul_assoc (insertion A),Matrix.mul_assoc (insertion A),Matrix.trace_mul_comm]

def cyclicBlock (A B C D : M N) :=
  loop A B C D+loop B C D A+loop C D A B+loop D A B C

theorem cyclic_block (A B C D : M N) : cyclicBlock A B C D=4*loop A B C D := by
  have E1:=loop_rotate A B C D
  have E2:=loop_rotate B C D A
  have E3:=loop_rotate C D A B
  unfold cyclicBlock
  rw [←E3,←E2,←E1]
  ring

def fullSym (A B C D : M N) :=
  (cyclicBlock A B C D+cyclicBlock A B D C+cyclicBlock A C B D+
   cyclicBlock A C D B+cyclicBlock A D B C+cyclicBlock A D C B)/24

theorem full_sym_exact (A B C D : M N) : fullSym A B C D=symLoop A B C D := by
  simp only [fullSym,cyclic_block,symLoop]
  ring

theorem traceVec_surj {N : ℕ} (hn : 0<N) : Function.Surjective (traceVec N) := by
  have C : (N:ℂ)≠0 := by exact_mod_cast hn.ne'
  intro z
  refine ⟨fun _=>z/N,?_⟩
  change (∑ i : Fin N,z/(N:ℂ))=z
  simp
  field_simp [C]

theorem actual_adjoint_dimension {N : ℕ} (hn : 0<N) : Module.finrank ℂ (sl N)=N^2-1 := by
  have H:=(traceVec N).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (traceVec_surj hn),finrank_top,
    Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at H
  change 1+Module.finrank ℂ (sl N)=N*N at H
  rw [pow_two]
  omega

def quadDynamics (z : ℝ) : ℂ := -(313*(Real.pi:ℂ)^6/90720+(z:ℂ)^2/16)
def quarticDynamics (z : ℝ) : ℂ := -(31*(Real.pi:ℂ)^6/7560+3*(z:ℂ)^2/2)

/-- The coefficient after dividing the four-loop contribution by
(α_s N/π)^4. z is the real ζ(3) of the external dynamical computation. -/
def cuspCoefficient (B : TraceBasis N ι) (z : ℝ) : ℂ :=
  quadDynamics z+quarticDynamics z*(generatorSquare B/((N:ℂ)^2-1)/(N:ℂ)^4)

theorem cusp_color_readout {N : ℕ} (hn : 1<N) (B : TraceBasis N ι) (z : ℝ) :
    cuspCoefficient B z =
      -(73*(Real.pi:ℂ)^6/20160+(z:ℂ)^2/8+
        (31*(Real.pi:ℂ)^6/5040+9*(z:ℂ)^2/4)/(N:ℂ)^2) := by
  rw [cuspCoefficient,quartic_relative_genus hn B]
  unfold quadDynamics quarticDynamics
  ring

theorem nonzero_negative_cusp_genus {N : ℕ} (hn : 1<N) (z : ℝ) :
    -(31*Real.pi^6/5040+9*z^2/4)/(N:ℝ)^2<0 := by
  have P : 0<31*Real.pi^6/5040+9*z^2/4 :=
    add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  apply div_neg_of_neg_of_pos (neg_lt_zero.mpr P)
  have H : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  positivity

#print axioms full_sym_exact
#print axioms actual_adjoint_dimension
#print axioms cusp_color_readout
#print axioms nonzero_negative_cusp_genus
end AdS5CFT4.Perturbative.QuarticAdjoint
