import AdS5CFT4.Perturbative.QuarticAdjointContraction
import AdS5CFT4.Perturbative.QuarticAdjointBasis

/-! # Actual normalized SU(N) quartic adjoint Casimir and cusp color

The standard generator normalization inserts a factor 1/2 in each
of the four contracted trace-pairings. We prove this factor by
expanding the actual multi-linear tensor in an arbitrary normalized
traceless generator basis and resolving the intervening unit sums.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.QuarticAdjoint
open Matrix Finset AdjointBox
open scoped BigOperators
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def generatorSquare (B : TraceBasis N ι) : ℂ := ∑ a : Slot→ι,(genD B a)^2

theorem dual_sum (B : TraceBasis N ι) (a : Slot→ι) :
    (∑ i : Color N,∑ j : Color N,
      (∏ k,2*B.T (a k) (j k) (i k))*colorD j i)=16*genD B a := by
  rw [Finset.sum_comm]
  have E := matrix_D_expansion (N:=N) (fun k=> (2:ℂ) • B.T (a k))
  simp only [Matrix.smul_apply,smul_eq_mul] at E
  rw [←E,(D N).map_smul_univ]
  change (∏ _ : Slot,RingHom.id ℂ (2:ℂ)) • D N (fun k=>B.T (a k)) = _
  simp only [RingHom.id_apply,Finset.prod_const,Fintype.card_fin,smul_eq_mul,genD]
  norm_num

theorem generator_pairing {N : ℕ} (hn : 0<N) (B : TraceBasis N ι) :
    pairing (colorD (N:=N)) colorD=16*generatorSquare B := by
  unfold pairing generatorSquare
  calc
    (∑ i : Color N,∑ j : Color N,colorD i j*colorD j i)=
        ∑ i : Color N,∑ j : Color N,∑ a : Slot→ι,
          (∏ k,2*B.T (a k) (j k) (i k))*genD B a*colorD j i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [unit_basis_expansion hn B i j]
      rw [Finset.sum_mul]
    _ = ∑ i : Color N,∑ a : Slot→ι,∑ j : Color N,
        (∏ k,2*B.T (a k) (j k) (i k))*genD B a*colorD j i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ a : Slot→ι,∑ i : Color N,∑ j : Color N,
        genD B a*((∏ k,2*B.T (a k) (j k) (i k))*colorD j i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [←Finset.mul_sum]
      rw [dual_sum]
      ring

theorem quartic_adjoint_exact {N : ℕ} (hn : 0<N) (B : TraceBasis N ι) :
    generatorSquare B=(N:ℂ)^2*((N:ℂ)^2-1)*((N:ℂ)^2+36)/24 := by
  have H:=generator_pairing hn B
  rw [actual_unit_contraction] at H
  linear_combination -H/16

theorem quartic_adjoint_normalized {N : ℕ} (hn : 1<N) (B : TraceBasis N ι) :
    generatorSquare B/((N:ℂ)^2-1)=(N:ℂ)^2*((N:ℂ)^2+36)/24 := by
  have A : (1:ℝ)<N := by exact_mod_cast hn
  have C : (N:ℂ)^2-1≠0 := by exact_mod_cast (show (N:ℝ)^2-1≠0 by nlinarith)
  rw [quartic_adjoint_exact (by omega) B]
  field_simp [C]

theorem quartic_relative_genus {N : ℕ} (hn : 1<N) (B : TraceBasis N ι) :
    generatorSquare B/((N:ℂ)^2-1)/(N:ℂ)^4 =
      (1/24:ℂ)*(1+36/(N:ℂ)^2) := by
  have E : (N:ℂ)≠0 := by exact_mod_cast (show N≠0 by omega)
  rw [quartic_adjoint_normalized hn B]
  field_simp [E] <;>ring

#print axioms quartic_adjoint_exact
#print axioms quartic_adjoint_normalized
#print axioms quartic_relative_genus
end AdS5CFT4.Perturbative.QuarticAdjoint
