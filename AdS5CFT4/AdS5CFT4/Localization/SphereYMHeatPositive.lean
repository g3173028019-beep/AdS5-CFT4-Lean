import AdS5CFT4.Localization.SphereYMHeatWilson

/-! The compact heat partition is an honest nonzero sum for positive
heat time, and fails even absolute summability for any nonpositive
time at any rank N>0. Common integer translations provide a genuine
infinite family with nonvanishing Weyl determinant. -/
noncomputable section
open MeasureTheory Finset Matrix Real Complex
namespace AdS5CFT4.Localization.SphereYMHeat

def lineLabel (N : ℕ) (k : ℤ) : Lattice N := fun i ↦ k+(i.val:ℤ)

theorem line_injective {N : ℕ} (hN : 0<N) : Function.Injective (lineLabel N) := by
  intro i j H
  have E := congrArg (fun m : Lattice N ↦ m ⟨0,hN⟩) H
  simpa [lineLabel] using E

theorem line_cartan (N : ℕ) (k : ℤ) :
    label (lineLabel N k) = fun i ↦ rho N i+(k:ℝ) := by
  funext i;simp [label,lineLabel,rho,offset]; ring

theorem rho_injective (N : ℕ) : Function.Injective (rho N) := by
  intro i j H
  apply Fin.ext
  unfold rho at H
  exact_mod_cast (show (i.val:ℝ)=j.val by linarith)

theorem line_det (N : ℕ) (k : ℤ) :
    (Matrix.vandermonde (label (lineLabel N k))).det = (Matrix.vandermonde (rho N)).det := by
  rw [line_cartan,Matrix.det_vandermonde_add]

theorem line_det_pos (N : ℕ) : 0 < (Matrix.vandermonde (rho N)).det^2 :=
  sq_pos_of_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr (rho_injective N))

def partitionTerm {N : ℕ} (A : ℝ) (m : Lattice N) : ℝ :=
  heatKernel A 0 0 (label m)

theorem partition_nonneg {N : ℕ} (A : ℝ) (m : Lattice N) : 0≤partitionTerm A m := by
  simp only [partitionTerm,heatKernel,Pi.zero_apply,add_zero,←pow_two]
  positivity

theorem partition_line {N : ℕ} (A : ℝ) (k : ℤ) :
    partitionTerm A (lineLabel N k) =
      (Matrix.vandermonde (rho N)).det^2 * ∏ i, Real.exp (-A*(label (lineLabel N k) i)^2) := by
  simp only [partitionTerm,heatKernel,Pi.zero_apply,add_zero,line_det,pow_two]

theorem partition_line_pos {N : ℕ} (A : ℝ) (k : ℤ) :
    0<partitionTerm A (lineLabel N k) := by
  rw [partition_line]; exact mul_pos (line_det_pos N) (prod_pos (fun i _ ↦ exp_pos _))

theorem partition_summable (N : ℕ) {A : ℝ} (hA : 0<A) :
    Summable (partitionTerm (N:=N) A) := by
  have H := heat_absolute hA (0:cartan N) 0 (offset N)
  apply H.congr
  intro m
  rw [Complex.norm_real,Real.norm_eq_abs]
  have C : (fun i ↦ offset N i + (m i:ℝ))=label m := by funext i;simp [label,add_comm]
  rw [C,←partitionTerm,abs_of_nonneg (partition_nonneg A m)]

theorem compactPartition_nonzero (N : ℕ) {A : ℝ} (hA : 0<A) :
    compactPartition N A ≠ 0 := by
  have H := (partition_summable N hA).sum_le_tsum ({lineLabel N 0}:Finset (Lattice N))
    (fun m _ ↦ partition_nonneg A m)
  rw [sum_singleton] at H
  have P : 0<∑' m : Lattice N,partitionTerm A m := (partition_line_pos A 0).trans_le H
  unfold compactPartition heatLattice
  have C (m : Lattice N) : (fun i ↦ offset N i+(m i:ℝ))=label m := by funext i;simp [label,add_comm]
  simp_rw [C]
  change (∑' m : Lattice N, (partitionTerm A m:ℂ)) / (N.factorial:ℂ) ≠ 0
  rw [←Complex.ofReal_tsum]
  exact div_ne_zero (by exact_mod_cast P.ne') (by positivity)

theorem nonpositive_unsummable {N : ℕ} (hN : 0<N) {A : ℝ} (hA : A≤0) :
    ¬Summable (partitionTerm (N:=N) A) := by
  intro H
  have S := H.comp_injective (line_injective hN)
  have E(k : ℤ) : (Matrix.vandermonde (rho N)).det^2 ≤ partitionTerm A (lineLabel N k) := by
    rw [partition_line]
    have T : 1 ≤ ∏ i,Real.exp (-A*(label (lineLabel N k) i)^2) :=
      one_le_prod₀ (fun i _ ↦ Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hA) (sq_nonneg _)))
    exact le_mul_of_one_le_right (sq_nonneg _) T
  have F : Summable (fun _ : ℤ ↦ (Matrix.vandermonde (rho N)).det^2) :=
    S.of_nonneg_of_le (fun _ ↦ sq_nonneg _) E
  exact (line_det_pos N).ne' (by simpa only [summable_const_iff] using F)

#print axioms partition_summable
#print axioms compactPartition_nonzero
#print axioms nonpositive_unsummable
end AdS5CFT4.Localization.SphereYMHeat
