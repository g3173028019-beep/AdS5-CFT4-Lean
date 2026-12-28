import AdS5CFT4.SUSY.RegularLong2222
import AdS5CFT4.SUSY.WardCrossing2222

/-! # Conditional unitary 2222 spectral crossing, with a positive-functional consequence
Actual atomic long blocks from the four-dimensional Casimir are inserted
with the genuine Wronskian diagonal, even-spin convention and nonnegative norm-squared OPE weights. The
short-multiplet input need not cross by itself. Both channel sums must
converge. A positive functional yields an upper bound on an individual
coefficient without replacing the spectrum by a finite fit. -/
noncomputable section
namespace AdS5CFT4.SUSY.StressBootstrap
open AdS5CFT4.SUSY.Long2222
open AdS5CFT4.SUSY.StressCross
open AdS5CFT4.Protected
open scoped Classical

structure LongDatum where
  dimension : ℝ
  spin : ℕ
  long_bound : (spin:ℝ)+2<dimension
  even_spin : Even spin
  coupling : ℂ

def weight (d:LongDatum) : ℝ := ‖d.coupling‖^2*(1/2:ℝ)^d.spin

theorem weight_nonneg (d:LongDatum) : 0≤weight d := by unfold weight; positivity

theorem weight_BRR (d:LongDatum) : weight d=‖d.coupling‖^2*(-1/2:ℝ)^d.spin := by
  rw [show (-1/2:ℝ)= -(1/2) by ring,d.even_spin.neg_pow]; rfl

def term (d:LongDatum) (z w:ℂ) := (weight d:ℂ)*regularAtomic d.dimension d.spin z w
def kernel (d:LongDatum) (z w:ℂ) := (v z w)^2*regularAtomic d.dimension d.spin z w-
  (u z w)^2*regularAtomic d.dimension d.spin (1-z) (1-w)
def series {ι:Type*} (d:ι→LongDatum) (z w:ℂ) := ∑' i,term (d i) z w

theorem kernel_series {ι:Type*} (d:ι→LongDatum) {z w:ℂ} (L:Summable (fun i↦term (d i) z w))
    (R:Summable (fun i↦term (d i) (1-z) (1-w))) :
    HasSum (fun i↦(weight (d i):ℂ)*kernel (d i) z w) (gap (series d) z w) := by
  have q:=(L.hasSum.mul_left ((v z w)^2)).sub (R.hasSum.mul_left ((u z w)^2))
  have e : (fun i ↦ (weight (d i):ℂ)*kernel (d i) z w)=
      (fun i ↦ (v z w)^2*term (d i) z w-(u z w)^2*term (d i) (1-z) (1-w)) := by
    funext i; unfold term kernel; ring
  rw [e]; exact q

/-- Complete crossing iff a sum of actual crossing vectors cancels the short
defect. This form remains valid on Ward-zero loci without division by R. -/
theorem full_crossing_iff {ι:Type*} (d:ι→LongDatum) (short:Four) {z w a b:ℂ}
    (V:v z w≠0) (ha:a≠1) (hb:b≠1) (L:Summable (fun i↦term (d i) z w))
    (R:Summable (fun i↦term (d i) (1-z) (1-w))) :
    defect (dressed short (series d)) z w a b=0 ↔
    defect short z w a b + Ward2222.pref z w a b*(∑' i,(weight (d i):ℂ)*kernel (d i) z w)=0 := by
  rw [separate_defect _ _ V ha hb,(kernel_series d L R).tsum_eq]

/-- A useful physical projection is a=b=0, where the Ward prefactor is one;
the right hand side of the long bootstrap equation comes from *short*, not
from declaring subtracted free-theory coefficients positive. -/
theorem physical_sum {ι:Type*} (d:ι→LongDatum) (short:Four) {z w:ℂ}
    (V:v z w≠0) (L:Summable (fun i↦term (d i) z w)) (R:Summable (fun i↦term (d i) (1-z) (1-w)))
    (cross:defect (dressed short (series d)) z w 0 0=0) :
    HasSum (fun i↦(weight (d i):ℂ)*kernel (d i) z w) (-defect short z w 0 0) := by
  have H:=(full_crossing_iff d short V zero_ne_one zero_ne_one L R).mp cross
  simp only [Ward2222.pref,mul_zero,sub_zero,mul_one,one_mul] at H
  have e : gap (series d) z w= -defect short z w 0 0 := by rw [← (kernel_series d L R).tsum_eq]; linear_combination H
  rw [← e]; exact kernel_series d L R

theorem functional_bound {ι:Type*} (d:ι→LongDatum) {z w source:ℂ}
    (S:HasSum (fun i↦(weight (d i):ℂ)*kernel (d i) z w) source) (f:ℂ→L[ℝ]ℝ)
    (nonneg:∀i,0≤f (kernel (d i) z w)) (j:ι) (strict:0<f (kernel (d j) z w)) :
    0≤f source ∧ weight (d j)≤f source/f (kernel (d j) z w) := by
  have T : HasSum (fun i↦weight (d i)*f (kernel (d i) z w)) (f source) := by
    convert f.hasSum S using 1
    funext i; change _=f ((weight (d i)) • kernel (d i) z w)
    rw [map_smul,smul_eq_mul]
  have P (i) : 0≤weight (d i)*f (kernel (d i) z w) := mul_nonneg (weight_nonneg _) (nonneg i)
  have lower : weight (d j)*f (kernel (d j) z w)≤f source := by
    rw [← T.tsum_eq]; exact T.summable.le_tsum j (fun i _ ↦ P i)
  exact ⟨(P j).trans lower,(le_div_iff₀ strict).mpr lower⟩

#print axioms full_crossing_iff
#print axioms functional_bound
end AdS5CFT4.SUSY.StressBootstrap
