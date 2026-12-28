import AdS5CFT4.Gauge.CenterSplit
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The finite-rank 4d anomaly dictionary with quantum input exposed

Convention: <T^μ_μ> = (c W² − a E₄)/(16π²), up to the removable ∇²R term.
The free scalar/Weyl/Maxwell heat-kernel coefficients and the superconformal
R-current to Weyl-anomaly Ward formula are stated as two independent *input
normalizations*, not as derived quantum dynamics. Their N=4 field sums agree.
The finite-rank subtraction comes from rank-nullity on the actual trace-free
colour space, not a replacement N²→N²−1 put into the final answer by hand.

Primary sources: S. Gubser, arXiv:hep-th/9807164, table 1;
D. Anselmi et al., arXiv:hep-th/9711035 on the N=1 anomaly relations.
-/
namespace AdS5CFT4.Gauge.Anomaly
open scoped BigOperators
open AdS5CFT4.Gauge

noncomputable def colourTrace (N : ℕ) : Colour N ℂ →ₗ[ℂ] ℂ :=
  Matrix.traceLinearMap (Fin N) ℂ ℂ

noncomputable def adjointDim (N : ℕ) := Module.finrank ℂ (LinearMap.ker (colourTrace N))

theorem actual_adjoint_rank (N : ℕ) (hn : 0<N) : adjointDim N + 1 = N^2 := by
  haveI : NeZero N := ⟨Nat.ne_of_gt hn⟩
  have h : Function.Surjective (colourTrace N) := Matrix.trace_surjective
  have f := (colourTrace N).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_self] at f
  simpa only [adjointDim, Colour, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self,mul_one,pow_two,add_comm 1] using f

abbrev Species := ScalarLabel ⊕ (Fin 4 ⊕ Unit)
def freeWeightA : Species → ℚ := Sum.elim (fun _ => 1/360) (Sum.elim (fun _ => 11/720) (fun _ => 31/180))
def freeWeightC : Species → ℚ := Sum.elim (fun _ => 1/120) (Sum.elim (fun _ => 1/40) (fun _ => 1/10))
def freeA (d : ℕ) : ℚ := ∑ _ : Fin d, ∑ s : Species, freeWeightA s
def freeC (d : ℕ) : ℚ := ∑ _ : Fin d, ∑ s : Species, freeWeightC s

theorem free_count (d : ℕ) : freeA d = (d:ℚ)/4 ∧ freeC d = (d:ℚ)/4 := by
  constructor <;> norm_num [freeA,freeC,freeWeightA,freeWeightC,Fintype.sum_sum_type,ScalarLabel,
    nsmul_eq_mul] <;> ring

/-- One Weyl gaugino and the three Weyl partners of the N=1 chiral fields.
The chiral scalars have R=2/3; the traced charges here are the fermionic ones. -/
def rCharge (f : Fin 4) : ℚ := if f = 0 then 1 else -1/3

def Rmatrix (d : ℕ) : Matrix (Fin d × Fin 4) (Fin d × Fin 4) ℚ :=
  Matrix.diagonal fun p => rCharge p.2

theorem fermion_R_traces (d : ℕ) :
    (Rmatrix d).trace = 0 ∧ ((Rmatrix d)^3).trace = 8*(d:ℚ)/9 := by
  constructor <;> norm_num [Rmatrix,Matrix.diagonal_pow,Matrix.trace_diagonal,Fintype.sum_prod_type,
    Fin.sum_univ_four,rCharge,nsmul_eq_mul] <;> ring

/-- Standard N=1 anomaly relations as *functionals* of the finite-dimensional
fermion charge traces. They are not project axioms about an interacting CFT. -/
def fromR_A (d : ℕ) : ℚ := (3/32) * (3 * ((Rmatrix d)^3).trace - (Rmatrix d).trace)
def fromR_C (d : ℕ) : ℚ := (1/32) * (9 * ((Rmatrix d)^3).trace - 5 * (Rmatrix d).trace)

theorem r_current_matches_free (d : ℕ) : fromR_A d = freeA d ∧ fromR_C d = freeC d := by
  have h := fermion_R_traces d
  have f := free_count d
  constructor <;> simp only [fromR_A,fromR_C,h.1,h.2,f.1,f.2] <;> ring

theorem exact_su_colour_factor (N : ℕ) (hn : 0<N) :
    fromR_A (adjointDim N) = ((N:ℚ)^2-1)/4 ∧ fromR_C (adjointDim N) = ((N:ℚ)^2-1)/4 := by
  have n : (adjointDim N : ℚ)+1=(N:ℚ)^2 := by exact_mod_cast actual_adjoint_rank N hn
  obtain ⟨a,c⟩ := r_current_matches_free (adjointDim N)
  obtain ⟨u,v⟩ := free_count (adjointDim N)
  rw [a,c,u,v]; constructor <;> linarith

/-- Distinguish the decoupled U(1) multiplet from the interacting SU(N) sector.
This is an O(1) difference, not a relative O(1) error at large rank. -/
theorem center_anomaly (N : ℕ) (hn : 0<N) :
    freeA (N^2) - fromR_A (adjointDim N) = 1/4 ∧
      freeC (N^2) - fromR_C (adjointDim N) = 1/4 := by
  obtain ⟨fa,fc⟩ := free_count (N^2)
  obtain ⟨sa,sc⟩ := exact_su_colour_factor N hn
  rw [fa,fc,sa,sc, Nat.cast_pow]; constructor <;> ring

#print axioms actual_adjoint_rank
#print axioms r_current_matches_free
#print axioms exact_su_colour_factor
end AdS5CFT4.Gauge.Anomaly
