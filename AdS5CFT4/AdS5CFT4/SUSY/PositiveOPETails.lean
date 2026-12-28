import AdS5CFT4.SUSY.RadialLongProfile
import AdS5CFT4.SUSY.StressBootstrap

/-! # Quantitative convergence of the true diagonal stress-multiplet OPE
There is no axiom of convergence at every configuration: it is enough to
supply the actual positive long-spectrum sum at one larger diagonal point.
The spectral tail above Δ≥D is then bounded by (r/s)^D times that sum.
The independent short contribution is not asserted positive. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveOPE
open AdS5CFT4.SUSY.PositiveBlock AdS5CFT4.SUSY.Long2222
open AdS5CFT4.SUSY.StressBootstrap
open Finset Filter
open scoped Topology

def contribution (d:LongDatum) (r:ℝ) := weight d*(regularAtomic d.dimension d.spin r r).re
def tail (d:LongDatum) (D r:ℝ) := if D≤d.dimension then contribution d r else 0
def total {ι:Type*} (d:ι→LongDatum) (r:ℝ) := ∑' i,contribution (d i) r

theorem contribution_nonneg (d:LongDatum) {r:ℝ} (r0:0<r) (r1:r<1) : 0≤contribution d r := by
  have H:=(diagonal_lower_bound d.long_bound r0 r1).1
  exact mul_nonneg (weight_nonneg d) ((by positivity :0≤(d.spin+1:ℕ)*r^d.dimension).trans H)

theorem contribution_complex (d:LongDatum) {r:ℝ} (r0:0<r) (r1:r<1) :
    (contribution d r:ℂ)=term d r r := by
  have h:(((regularAtomic d.dimension d.spin r r).re:ℝ):ℂ)=regularAtomic d.dimension d.spin r r :=
    Complex.ext rfl (diagonal_lower_bound d.long_bound r0 r1).2.symm
  rw [contribution,term,Complex.ofReal_mul,h]

theorem ratio_le (d:LongDatum) {r s D:ℝ} (r0:0<r) (rs:r ≤ s) (s1:s<1) (dD:D≤d.dimension) :
    contribution d r≤(r/s)^D*contribution d s := by
  have h:=radial_ratio d.long_bound r0 rs s1
  have s0:=r0.trans_le rs; have p:=Real.rpow_le_rpow_of_exponent_ge
    (div_pos r0 s0) ((div_le_one s0).mpr rs) dD
  calc
    _≤(r/s)^d.dimension*contribution d s := by
      unfold contribution
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left h (weight_nonneg d)
    _≤_ := mul_le_mul_of_nonneg_right p (contribution_nonneg d s0 s1)

theorem single_radius {ι:Type*} (d:ι→LongDatum) {r s:ℝ} (r0:0<r) (rs:r ≤ s) (s1:s<1)
    (S:Summable (fun i ↦ contribution (d i) s)) :
    Summable (fun i ↦ contribution (d i) r) :=
  .of_nonneg_of_le (fun i ↦ contribution_nonneg _ r0 (rs.trans_lt s1)) (fun i ↦ by
    have B:= (d i).long_bound
    have k:0≤((d i).spin:ℝ) := by positivity
    simpa only [Real.rpow_zero,one_mul] using ratio_le (d i) r0 rs s1 (D:=0) (by linarith)) S

theorem tail_bound {ι:Type*} (d:ι→LongDatum) {r s:ℝ} (r0:0<r) (rs:r ≤ s) (s1:s<1)
    (S:Summable (fun i ↦ contribution (d i) s)) (D:ℝ) :
    Summable (fun i ↦ tail (d i) D r) ∧ 0≤∑' i,tail (d i) D r ∧
      ∑' i,tail (d i) D r≤(r/s)^D*total d s := by
  have s0:=r0.trans_le rs
  have P (i:ι) : 0≤tail (d i) D r := by
    unfold tail;split_ifs;exact contribution_nonneg _ r0 (rs.trans_lt s1);rfl
  have Q (i:ι) : tail (d i) D r≤(r/s)^D*contribution (d i) s := by
    unfold tail;split_ifs with h
    · exact ratio_le _ r0 rs s1 h
    · exact mul_nonneg (Real.rpow_nonneg (div_nonneg r0.le s0.le) _) (contribution_nonneg _ s0 s1)
  have R:=S.mul_left ((r/s)^D)
  have T:=Summable.of_nonneg_of_le P Q R
  exact ⟨T,tsum_nonneg P,(T.tsum_le_tsum Q R).trans_eq (tsum_mul_left)⟩

/-- A finite spectral window below D can contain only this much weighted
OPE strength, even if several superprimaries share a dimension and spin. -/
theorem finite_weight_bound {ι:Type*} (d:ι→LongDatum) {r D:ℝ} (r0:0<r) (r1:r<1)
    (S:Summable (fun i ↦ contribution (d i) r)) (window:Finset ι)
    (below:∀i∈window,(d i).dimension≤D) :
    (∑ i ∈window,weight (d i)*((d i).spin+1:ℕ))*r^D≤total d r := by
  rw [sum_mul]
  apply le_trans (sum_le_sum (fun i hi ↦ ?_)) (S.sum_le_tsum window (fun i _ ↦ contribution_nonneg _ r0 r1))
  have p:=Real.rpow_le_rpow_of_exponent_ge r0 r1.le (below i hi)
  have q:=(diagonal_lower_bound (d i).long_bound r0 r1).1
  have a:=mul_le_mul_of_nonneg_left p (show (0:ℝ)≤((d i).spin+1:ℕ) by positivity)
  simpa only [contribution,mul_assoc] using mul_le_mul_of_nonneg_left (a.trans q) (weight_nonneg _)

#print axioms single_radius
#print axioms tail_bound
#print axioms finite_weight_bound
end AdS5CFT4.SUSY.PositiveOPE
