import AdS5CFT4.SUSY.ComplexLongEnvelope
import AdS5CFT4.SUSY.PositiveOPETails
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # A single positive spectral datum controls the 2222 OPE on the bidisk
A positive diagonal long sum at s<1 supplies absolute and uniform convergence
throughout the slit bidisk, exponential high-dimension truncation on smaller
bidisks, and legitimate termwise first derivatives. The spectral datum is
not constructed or inferred merely from formal crossing. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveOPE
open AdS5CFT4.SUSY.Schur AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.Long2222
open AdS5CFT4.SUSY.StressBootstrap Finset Filter
open scoped Topology ENNReal

def disk (r:ℝ) := {z:ℂ | ‖z‖<r ∧ z∈Complex.slitPlane}
def bidisk (r:ℝ) := (disk r) ×ˢ (disk r)

theorem disk_open (r:ℝ) : IsOpen (disk r) :=
  (isOpen_lt (continuous_norm (E:=ℂ)) (continuous_const (y:=r))).inter Complex.isOpen_slitPlane

theorem term_envelope (d:LongDatum) {r:ℝ} (r0:0<r) (r1:r<1) {z w:ℂ} (Z:z∈disk r) (W:w∈disk r) :
    ‖term d z w‖≤contribution d r := by
  unfold term contribution
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg d)]
  exact mul_le_mul_of_nonneg_left (disk_envelope d.long_bound r0 r1 Z.1 W.1 Z.2 W.2) (weight_nonneg d)

theorem absolute {ι:Type*} (d:ι→LongDatum) {s:ℝ} (s0:0<s) (s1:s<1)
    (S:Summable (fun i ↦ contribution (d i) s)) {z w:ℂ} (Z:z∈disk s) (W:w∈disk s) :
    Summable (fun i ↦ ‖term (d i) z w‖) :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ term_envelope (d i) s0 s1 Z W) S

theorem uniform {ι:Type*} (d:ι→LongDatum) {s:ℝ} (s0:0<s) (s1:s<1)
    (S:Summable (fun i ↦ contribution (d i) s)) :
    TendstoUniformlyOn (fun t:Finset ι ↦ fun (x : ℂ × ℂ) ↦ ∑ i∈t,term (d i) x.1 x.2)
      (fun x ↦ StressBootstrap.series d x.1 x.2) atTop (bidisk s) :=
  tendstoUniformlyOn_tsum S (fun i x hx ↦ term_envelope (d i) s0 s1 hx.1 hx.2)

def complexTail (d:LongDatum) (D:ℝ) (z w:ℂ) := if D≤d.dimension then term d z w else 0

theorem complex_tail_bound {ι:Type*} (d:ι→LongDatum) {r s:ℝ} (r0:0<r) (rs:r ≤ s) (s1:s<1)
    (S:Summable (fun i ↦ contribution (d i) s)) (D:ℝ) {z w:ℂ} (Z:z∈disk r) (W:w∈disk r) :
    ‖∑' i,complexTail (d i) D z w‖≤(r/s)^D*total d s := by
  have ⟨T,_,B⟩:=tail_bound d r0 rs s1 S D
  have Q (i:ι) : ‖complexTail (d i) D z w‖≤tail (d i) D r := by
    unfold complexTail tail;split_ifs
    · exact term_envelope _ r0 (rs.trans_lt s1) Z W
    · simp
  have R:=Summable.of_nonneg_of_le (fun i↦norm_nonneg _) Q T
  exact (norm_tsum_le_tsum_norm R).trans ((R.tsum_le_tsum Q T).trans B)

theorem holomorphic_terms (d:LongDatum) {s:ℝ} (s1:s<1) {w:ℂ} (W:w∈disk s) :
    DifferentiableOn ℂ (fun z ↦ term d z w) (disk s) := by
  intro z Z
  have X:InPatch z:=⟨ENNReal.coe_lt_coe.mpr (show ‖z‖₊<1 from Z.1.trans s1),Z.2⟩
  exact ((regular_holo d.long_bound X (Complex.slitPlane_ne_zero W.2)).differentiableAt.const_mul (weight d:ℂ)).differentiableWithinAt

theorem deriv_series {ι:Type*} (d:ι→LongDatum) {s:ℝ} (s0:0<s) (s1:s<1)
    (S:Summable (fun i ↦ contribution (d i) s)) {z w:ℂ} (Z:z∈disk s) (W:w∈disk s) :
    DifferentiableAt ℂ (fun x ↦ StressBootstrap.series d x w) z ∧
    HasSum (fun i ↦ deriv (fun x ↦ term (d i) x w) z) (deriv (fun x ↦ StressBootstrap.series d x w) z) := by
  have H:=fun i ↦ holomorphic_terms (d i) s1 W
  have B:=fun i x (X:x∈disk s) ↦ term_envelope (d i) s0 s1 X W
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm S H (disk_open s) B).differentiableAt ((disk_open s).mem_nhds Z),
    Complex.hasSum_deriv_of_summable_norm S H (disk_open s) B Z⟩

#print axioms uniform
#print axioms complex_tail_bound
#print axioms deriv_series
end AdS5CFT4.SUSY.PositiveOPE
