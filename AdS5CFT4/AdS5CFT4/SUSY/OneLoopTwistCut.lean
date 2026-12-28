import AdS5CFT4.SUSY.OneLoopTwistHarmonics
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The one-loop tree square as a genuine function on the lightcone disk
We sum over every twist-four even-spin exchange and interchange the Taylor
and spin sums using nonnegativity and domination by the full tree tower.
No unitarity claim at higher twist (where operator mixing starts) is used. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC
open TwistFour Hahn

def term2 (z:ℝ)(n i:ℕ):=charge (2*i)*term z n i
def mode (V:ℝ)(i:ℕ):=disconnected (2*i)*gammaSG (2*i)^2/8*spin (2*i) (1-V)
def cut (V:ℝ):=∑'i,mode V i

theorem tree_sum {V:ℝ}(v:0<V)(h:V≤1):Summable (fun i↦head (2*i)*spin (2*i) (1-V)):=by
  apply ((tower v h).summable.mul_left (-5)).congr
  intro i;ring
theorem joint {V:ℝ}(v:0<V)(h:V≤1):Summable (Function.uncurry (term2 (1-V))):=by
  let z:=1-V
  have Z:0≤z:=by unfold z;linarith
  have D:z<1:=by unfold z;linarith
  have F:Summable (fun t:ℕ×ℕ↦term z t.2 t.1):=by
    apply (summable_prod_of_nonneg (fun p↦positive Z _ _)).mpr
    refine ⟨fun i↦(spin_column Z D i).summable,?_⟩
    simp only [(spin_column Z D _).tsum_eq];exact tree_sum v h
  apply Summable.of_nonneg_of_le (fun p↦mul_nonneg (charge_pos _).le (positive Z _ _)) _ F.prod_symm
  intro p
  exact mul_le_of_le_one_left (positive Z _ _) (charge_le _)

theorem row_series (z:ℝ)(n:ℕ):HasSum (term2 z n) (z^n*closed n):=by
  rw [←exact_coef,coef,mul_sum]
  have H:HasSum (term2 z n) (∑i∈range (n+1),term2 z n i):=hasSum_sum_of_ne_finset_zero (by
    intro i hi;rw [mem_range] at hi;simp [term2,term,row,show ¬2*i≤n by omega])
  convert H using 1;apply sum_congr rfl;intro i hi;unfold term2 term cutRow;ring

theorem col_series {V:ℝ}(v:0<V)(h:V≤1)(i:ℕ):HasSum (fun n↦term2 (1-V) n i) (mode V i):=by
  have H:=(spin_column (z:=1-V) (by linarith) (by linarith) i).mul_left (charge (2*i))
  unfold mode;rw [←square_weight,mul_assoc];exact H

theorem mpos {V:ℝ}(v:0<V)(h:V≤1)(i:ℕ):0≤mode V i:=by
  rw [←(col_series v h i).tsum_eq]
  exact tsum_nonneg (fun n↦mul_nonneg (charge_pos _).le (positive (sub_nonneg.mpr h) n i))

theorem all_spins {V:ℝ}(v:0<V)(h:V≤1):Summable (mode V) ∧
    HasSum (fun n:ℕ↦(1-V)^n*closed n) (cut V):=by
  let z:=1-V
  have Z:0≤z:=by unfold z;linarith
  have J:=joint v h
  have S:Summable (mode V):=by
    have T:=(summable_prod_of_nonneg (f:=fun p:ℕ×ℕ↦term2 z p.2 p.1)
      (fun p↦mul_nonneg (charge_pos _).le (positive Z _ _))).mp J.prod_symm
    exact T.2.congr (fun i↦(col_series v h i).tsum_eq)
  refine ⟨S,?_⟩
  have T:=(summable_prod_of_nonneg (f:=Function.uncurry (term2 z))
    (fun p↦mul_nonneg (charge_pos _).le (positive Z _ _))).mp J
  have F:=J.tsum_comm
  simp only [(row_series z _).tsum_eq,(col_series v h _).tsum_eq] at F
  change (∑'i,mode V i)=(∑'n,∑'i,term2 z n i) at F
  simp_rw [(row_series z _).tsum_eq] at F
  unfold cut;rw [F];exact (T.2.congr (fun n↦(row_series z n).tsum_eq)).hasSum

theorem at_equal:cut 1=1/5:=by
  have H:=(all_spins (V:=1) (by norm_num) (by norm_num)).2.tsum_eq
  rw [tsum_eq_single 0 (fun n hn↦by simp [hn])] at H
  norm_num [closed,harmonic] at H ⊢;linarith only [H]

#print axioms all_spins
end AdS5CFT4.SUSY.OneLoopLC
