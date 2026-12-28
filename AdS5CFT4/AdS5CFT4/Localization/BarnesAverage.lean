import AdS5CFT4.Localization.BarnesExpansion
import AdS5CFT4.Localization.MassIntegrated
/-! # All-order finite-rank perturbative expansion with global signed remainder
The Ward response is measured before the expansion. The explicit bound
contains its true even gap moment, not a spectral support cutoff. -/
open MeasureTheory Finset Real Filter
noncomputable section
namespace AdS5CFT4.Localization.BarnesAverage
open MassKernel MassCurvature MassLaplacianKernel BarnesExpansion MassModular MassIntegrated MassPairs

def approxK (L : ℕ) (x : ℝ) := ∑ l∈range L,coefficient (l+1) x*MassKernel.moment (2*(l+1)+1)
def coef (d : ℕ) (s : ℝ) := coefficient d s*MassKernel.moment (2*d+1)
def approxP (N L : ℕ) (s : ℝ) := ∑ l∈range L,coef (l+1) s*P N (2*(l+1))
def ins {N} (L : ℕ) (s : ℝ) (x : cartan N) := ∑ i,∑ j,approxK L (s*X i j x)

theorem approx_sum (L : ℕ) (x : ℝ) : HasSum (fun n ↦modePartial n L x) (approxK L x) := by
  induction L with
  | zero => simp [modePartial,approxK]
  | succ L ih =>
    have H := ((sum_moment (by omega : 1<2*(L+1)+1)).hasSum).mul_left (coefficient (L+1) x)
    have F := ih.add H
    simpa only [modePartial,approxK,sum_range_succ,div_eq_mul_inv,one_mul,MassKernel.moment] using F

theorem kernel_band {L : ℕ} (hL : 1≤L) (x : ℝ) :
    0≤(-1:ℝ)^L*(J x-approxK L x) ∧ (-1:ℝ)^L*(J x-approxK L x)≤
    c (L+1)*x^(2*(L+1))*MassKernel.moment (2*(L+1)+1) := by
  have S := ((as_sum x).sub (approx_sum L x)).mul_left ((-1:ℝ)^L)
  have H := (sum_moment (by omega : 1<2*(L+1)+1)).hasSum.mul_left (c (L+1)*x^(2*(L+1)))
  refine ⟨hasSum_le (fun n ↦(mode_bound n hL x).1) hasSum_zero S,hasSum_le (fun n ↦?_) S H⟩
  exact (mode_bound n hL x).2.trans_eq (by ring)

theorem ins_eq {N} (L : ℕ) (s : ℝ) (x : cartan N) :
    ins L s x=∑ l∈range L,coef (l+1) s*pair (2*(l+1)) x := by
  induction L with
  | zero => simp [ins,approxK]
  | succ L ih =>
    rw [sum_range_succ,←ih]
    have H (i j : Fin N) : approxK (L+1) (s*X i j x)=approxK L (s*X i j x)+
        coef (L+1) s*(x i-x j)^(2*(L+1)) := by
      simp only [approxK,sum_range_succ,coefficient,coef,X,mul_pow];ring
    simp only [ins,H,Finset.sum_add_distrib,←Finset.mul_sum,pair]

theorem int_ins (N L : ℕ) (s : ℝ) : Integrable (ins (N:=N) L s) (weylMeasure N) := by
  simp_rw [show ins (N:=N) L s=fun x ↦∑ l∈range L,coef (l+1) s*pair (2*(l+1)) x from funext (ins_eq L s)]
  exact integrable_finsetSum _ (fun l _ ↦(int_pair _ _).const_mul _)
theorem average_ins (N L : ℕ) (s : ℝ) : (∫ x,ins L s x ∂weylMeasure N)/partition N=approxP N L s := by
  simp_rw [ins_eq]
  rw [integral_finsetSum _ (fun l _ ↦(int_pair N _).const_mul _)]
  simp only [approxP,P,integral_const_mul,Finset.sum_div,mul_div_assoc]

theorem point {N L : ℕ} (hL : 1≤L) (s : ℝ) (x : cartan N) :
    0≤(-1:ℝ)^L*(pairJ s x-ins L s x) ∧ (-1:ℝ)^L*(pairJ s x-ins L s x)≤
      c (L+1)*s^(2*(L+1))*MassKernel.moment (2*(L+1)+1)*pair (2*(L+1)) x := by
  simp only [pairJ,ins,pair,←sum_sub_distrib,Finset.mul_sum]
  refine ⟨sum_nonneg (fun i _ ↦sum_nonneg (fun j _ ↦(kernel_band hL _).1)),
    sum_le_sum (fun i _ ↦sum_le_sum (fun j _ ↦?_))⟩
  exact (kernel_band hL _).2.trans_eq (by unfold X;rw [mul_pow];ring)

/-- Uniform global remainder for every positive truncation order L, every
real eigenvalue coupling s, and every finite rank; no assertion of
convergence of the Taylor series for the integrated observable. -/
theorem all_order (N : ℕ) {L : ℕ} (hL : 1≤L) (s : ℝ) :
    0≤(-1:ℝ)^L*(G N s-approxP N L s) ∧ (-1:ℝ)^L*(G N s-approxP N L s)≤
      c (L+1)*s^(2*(L+1))*MassKernel.moment (2*(L+1)+1)*P N (2*(L+1)) := by
  let Z := fun x : cartan N ↦(-1:ℝ)^L*(pairJ s x-ins L s x)
  have J : Integrable (pairJ (N:=N) s) (weylMeasure N) :=
    integrable_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦int_pairJ s i j))
  have K := int_ins N L s
  have I : Integrable Z (weylMeasure N) := (J.sub K).const_mul _
  have lo : 0≤∫ x,Z x ∂weylMeasure N := integral_nonneg (fun x ↦(point hL s x).1)
  have hi := integral_mono I ((int_pair N (2*(L+1))).const_mul _) (fun x ↦(point hL s x).2)
  unfold Z at lo hi
  simp only [integral_const_mul, integral_sub J K] at lo hi
  rw [true_integral,←average_ins];unfold P
  have q := partition_pos N
  constructor <;> field_simp <;> linarith only [lo,hi]
#print axioms all_order
end AdS5CFT4.Localization.BarnesAverage
