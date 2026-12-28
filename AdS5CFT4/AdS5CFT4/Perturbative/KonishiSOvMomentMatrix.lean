import AdS5CFT4.Perturbative.KonishiSOvMomentMeasure
import AdS5CFT4.Perturbative.KonishiSOvFiniteCutoff
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The finitely many low moments can be supplied by the original
regularization; this is independent of the actual ordinary
integrals at high indices. The resulting row-differenced bottom
matrix has absolutely summable entries and physical cutoffs
converge in entry ℓ¹, including the actual terminal row. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Filter Finset Matrix MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

abbrev InfiniteMatrix:=ℕ→ℕ→ℂ
def lowCap(H:InfiniteMatrix)(r:ℝ)(b:ℕ):ℝ:=
  ∑ i∈range b,∑ j∈range b,‖H i j‖/r^(i+j)

theorem actual_all_moment_geometry(Q T:ShiftedQ)(HQ:∀a i,Measurable (Q a i))(HT:∀a i,Measurable (T a i))
    {g C:ℝ}(G:0<g)(C0:0≤C)(d p:ℕ)(H:InfiniteMatrix)
    (P:∀a:ℕ,0<a→∀u:ℝ,‖qBilinear Q T a u‖≤C*(1+|u|+(a:ℝ))^d)
    (E:∀ i j : ℕ, d + 4 ≤ i+j →H i j=rawMoment Q T g p i j):
    ∃ B:ℝ,0≤B ∧ ∀i j,‖H i j‖≤B*(invRho g)^(i+j):=by
  let r:=invRho g
  have R:0<r:=inverseRho_pos G
  let B:=|physicalMomentCap g C d| + lowCap H r (d+4)
  have L:0≤lowCap H r (d+4):=by unfold lowCap;apply sum_nonneg;intro i I;apply sum_nonneg;intro j J;positivity
  refine ⟨B,add_nonneg (abs_nonneg _) L,?_⟩
  intro i j
  by_cases M : d + 4 ≤ i+j
  · rw [E _ _ M]
    exact (actual_high_moment Q T HQ HT G C0 d p i j M P).2.trans
      (mul_le_mul_of_nonneg_right (by dsimp [B];linarith [le_abs_self (physicalMomentCap g C d)]) (pow_nonneg R.le _))
  · have I:i∈range (d+4):=mem_range.mpr (by omega)
    have J:j∈range (d+4):=mem_range.mpr (by omega)
    have U:‖H i j‖/r^(i+j)≤lowCap H r (d+4):=by
      unfold lowCap
      refine (single_le_sum (f:=fun j=>‖H i j‖/r^(i+j)) (by intro j J;positivity) J).trans ?_
      exact single_le_sum (f:=fun i=>∑j∈range (d+4),‖H i j‖/r^(i+j)) (by intro i I;apply sum_nonneg;intro j J;positivity) I
    have V:‖H i j‖/r^(i+j)≤B:=U.trans (by dsimp [B];linarith [abs_nonneg (physicalMomentCap g C d)])
    exact (div_le_iff₀ (pow_pos R _)).mp V

def infiniteRows(H:InfiniteMatrix)(i j:ℕ):ℂ:=H i j-H (i+1) j
def finiteH(H:InfiniteMatrix)(N:ℕ):Matrix (Fin N) (Fin N) ℂ:=fun i j=>H i.val j.val
def finiteRows(H:InfiniteMatrix)(N i j:ℕ):ℂ:=
  if I:i<N then if J:j<N then (rowDifference (R:=ℂ) N * finiteH H N : Matrix (Fin N) (Fin N) ℂ) ⟨i,I⟩ ⟨j,J⟩ else 0 else 0

theorem finiteRows_actual(H:InfiniteMatrix)(N i j:ℕ):
    finiteRows H N i j=if i<N ∧ j<N then H i j-(if i+1<N then H (i+1) j else 0) else 0:=by
  unfold finiteRows
  split
  · rename_i I
    split
    · rename_i J;rw [row_difference_actual];simp [I,J,finiteH]
    · rename_i J;simp [J]
  · rename_i I;simp [I]

theorem geometric_grid_summable{r:ℝ}(R:0≤r)(R1:r<1)(B:ℝ):
    Summable (fun ij:ℕ×ℕ=>B*r^(ij.1+ij.2)):=by
  have L:=summable_geometric_of_lt_one R R1
  simpa only [pow_add,mul_assoc] using (L.mul_of_nonneg L (fun i=>pow_nonneg R i) (fun i=>pow_nonneg R i)).mul_left B

theorem infinite_row_envelope(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j))(i j:ℕ):
    ‖infiniteRows H i j‖≤B*(1+r)*r^(i+j):=by
  unfold infiniteRows
  exact (norm_sub_le _ _).trans ((add_le_add (P _ _) (P _ _)).trans_eq
    (by rw [show i+1+j=i+j+1 by omega,pow_succ];ring))

theorem finite_row_envelope(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j))(N i j:ℕ):
    ‖finiteRows H N i j‖≤B*(1+r)*r^(i+j):=by
  rw [finiteRows_actual]
  split
  · split
    · exact infinite_row_envelope H R R1 B0 P i j
    · rw [sub_zero]
      exact (P _ _).trans (by nlinarith [mul_nonneg (mul_nonneg B0 R) (pow_nonneg R (i+j))])
  · rw [norm_zero];positivity

theorem actual_row_entry_summable(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,‖H i j‖≤B*r^(i+j)):
    Summable (fun ij:ℕ×ℕ=>‖infiniteRows H ij.1 ij.2‖) ∧
    ∀N,Summable (fun ij:ℕ×ℕ=>‖finiteRows H N ij.1 ij.2‖):=by
  have L:=geometric_grid_summable R R1 (B*(1+r))
  exact ⟨Summable.of_nonneg_of_le (fun ij=>norm_nonneg _) (fun ij=>infinite_row_envelope H R R1 B0 P _ _) L,
    fun N=>Summable.of_nonneg_of_le (fun ij=>norm_nonneg _) (fun ij=>finite_row_envelope H R R1 B0 P N _ _) L⟩

theorem row_cutoff_pointwise(H:InfiniteMatrix)(i j:ℕ):
    ∀ᶠ N:ℕ in atTop,finiteRows H N i j=infiniteRows H i j:=by
  filter_upwards [eventually_gt_atTop (max (i+1) j)] with N T
  have I:i+1<N:=(le_max_left _ _).trans_lt T
  have J:j<N:=(le_max_right _ _).trans_lt T
  simp [finiteRows_actual,infiniteRows,I,J,show i<N by omega]

#print axioms actual_all_moment_geometry
#print axioms actual_row_entry_summable
#print axioms row_cutoff_pointwise
end AdS5CFT4.Perturbative.KonishiSOv
