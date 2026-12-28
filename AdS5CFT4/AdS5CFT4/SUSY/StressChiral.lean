import AdS5CFT4.SUSY.LongAtomic2222
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Explicit protected stress-multiplet exchange on the chiral slice
In the BRR 2222 branching (tables 2–3) the stress primary [0,2,0] has
holomorphic channels (½ h_at(2), −h_at(1), 0), squared coefficient 2/c.
Here both atoms are evaluated from the actual Gauss coefficients into
logarithms. The branching/2c⁻¹ Ward prescription is external
representation input; the free SU(N) value c=(N²−1)/4 is separately
derived by the gauge lane from the actual traceless color dimension. -/
noncomputable section
namespace AdS5CFT4.SUSY.StressChiral
open AdS5CFT4.SUSY.Blocks
open AdS5CFT4.Gauge.Anomaly
open scoped ENNReal
def L (z:ℂ) := -Complex.log (1-z)
def ha1 (z:ℂ) := z*(gauss 1 1 2).sum z
def ha2 (z:ℂ) := (-1/2:ℂ)*z^2*(gauss 2 2 4).sum z

private theorem positive_nat_regular (k:ℕ) (hk:0<k) : Regular (k:ℂ) := by
  intro n h
  have e:=congrArg Complex.re h; simp at e
  linarith [show 0<(k:ℝ) by exact_mod_cast hk,show 0≤(n:ℝ) by positivity]

theorem coeff1 (n:ℕ) : (gauss 1 1 2).coeff n=1/(n+1:ℂ) := by
  induction n with
  | zero => norm_num [gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have s:=gauss_step 1 1 2 (positive_nat_regular 2 (by decide)) n
    rw [ih] at s
    have n1:(n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have n2:(n:ℂ)+2≠0 := by exact_mod_cast (show n+2≠0 by omega)
    push_cast; apply (mul_left_cancel₀ (mul_ne_zero n1 (by simpa [add_comm] using n2 : (2:ℂ)+n≠0)))
    linear_combination (norm := (field_simp [n1,n2,show (n:ℂ)+1+1=(n:ℂ)+2 by ring] <;> ring)) s

theorem coeff2 (n:ℕ) : (gauss 2 2 4).coeff n=6*(n+1:ℂ)/((n+2)*(n+3)) := by
  induction n with
  | zero => norm_num [gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have s:=gauss_step 2 2 4 (positive_nat_regular 4 (by decide)) n
    rw [ih] at s
    have n1:(n:ℂ)+1≠0 := by exact_mod_cast (show n+1≠0 by omega)
    have n2:(n:ℂ)+2≠0 := by exact_mod_cast (show n+2≠0 by omega)
    have n3:(n:ℂ)+3≠0 := by exact_mod_cast (show n+3≠0 by omega)
    have n4:(n:ℂ)+4≠0 := by exact_mod_cast (show n+4≠0 by omega)
    push_cast; apply (mul_left_cancel₀ (mul_ne_zero n1 (by simpa [add_comm] using n4 : (4:ℂ)+n≠0)))
    linear_combination (norm := (field_simp [n2,n3,n4,show (n:ℂ)+1+2=(n:ℂ)+3 by ring,show (n:ℂ)+1+3=(n:ℂ)+4 by ring] <;> ring)) s

theorem chiral1 {z:ℂ} (hz:‖z‖<1) : ha1 z=L z := by
  have rad : ‖z‖ₑ<1 := ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < 1 from hz)
  have S:=(powers (gauss 1 1 2) (rad.trans_le (gauss_radius _ _ _ (positive_nat_regular 2 (by decide))))).mul_left z
  have T:=Complex.hasSum_taylorSeries_neg_log' hz
  unfold ha1 L
  rw [← S.tsum_eq,← T.tsum_eq]; apply tsum_congr; intro n; rw [coeff1,pow_succ]; ring

/-- Multiplying by z removes the removable origin denominator in the closed
formula. This identity holds also at z=0. -/
theorem chiral2 {z:ℂ} (hz:‖z‖<1) : z*ha2 z= -3*((2-z)*L z-2*z) := by
  have rad : ‖z‖ₑ<1 := ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < 1 from hz)
  have S:=(powers (gauss 2 2 4) (rad.trans_le (gauss_radius _ _ _ (positive_nat_regular 4 (by decide))))).mul_left (z^3)
  let f:ℕ→ℂ:=fun n ↦ z^n/n
  have T : HasSum f (L z) := Complex.hasSum_taylorSeries_neg_log hz
  have T2:= (hasSum_nat_add_iff' 2).mpr T
  have T3:= (hasSum_nat_add_iff' 3).mpr T
  have W:=(T3.mul_left (12:ℂ)).sub (T2.mul_left (6*z))
  have e : z^3*(gauss 2 2 4).sum z=12*(L z-(z+z^2/2))-6*z*(L z-z) := by
    have S2 : ∑ i ∈ Finset.range 2,f i=z := by norm_num [f,Finset.sum_range_succ]
    have S3 : ∑ i ∈ Finset.range 3,f i=z+z^2/2 := by norm_num [f,Finset.sum_range_succ]
    rw [S2,S3] at W
    rw [← S.tsum_eq,← W.tsum_eq]; apply tsum_congr; intro n
    simp only [f,coeff2,Nat.cast_add,Nat.cast_ofNat]
    have n2:(n:ℂ)+2≠0 := by exact_mod_cast (show n+2≠0 by omega)
    have n3:(n:ℂ)+3≠0 := by exact_mod_cast (show n+3≠0 by omega)
    field_simp [n2,n3]; ring
  unfold ha2; linear_combination (-1/2:ℂ)*e

/-- Exact finite-color strength of the protected stress supermultiplet in
the BRR channel normalization, with the SU(N) trace mode removed. -/
theorem su_stress_factor (N:ℕ) (hN:2≤N) :
    2/(freeC (adjointDim N):ℂ)=8/((N:ℂ)^2-1) := by
  have e:=actual_adjoint_rank N (by omega)
  have h : (adjointDim N:ℂ) + 1 = (N:ℂ)^2 := by exact_mod_cast e
  rw [(free_count _).2]; push_cast; rw [← h]; ring

#print axioms chiral1
#print axioms chiral2
#print axioms su_stress_factor
end AdS5CFT4.SUSY.StressChiral
