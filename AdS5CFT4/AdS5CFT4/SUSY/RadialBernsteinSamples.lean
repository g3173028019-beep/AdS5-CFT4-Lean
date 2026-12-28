import AdS5CFT4.SUSY.RadialBernsteinEnergy
import Mathlib.Data.Nat.Choose.Sum
/-! Literal finite Euclidean samples give the Bernstein cutoff estimator.
Every binomial cell is expanded into its actual alternating finite radial
transfer powers. All exchanges with the infinite physical spectral sum
are finite linear combinations of absolutely summable original samples. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse
open Filter BigOperators Set Real
open scoped unitInterval Classical

def finiteDifference(n k:ℕ)(samples:ℕ→ℝ):ℝ:=
  ∑j∈Finset.range (n-k+1),(-1:ℝ)^j*((n-k).choose j:ℝ)*samples (k+j)

def measuredFilter(n:ℕ)(c:ℝ)(samples:ℕ→ℝ):ℝ:=
  ∑k∈highIndices n c,(n.choose k:ℝ)*finiteDifference n k samples

def sampleCell(f:ℝ→ℝ)(h:ℝ)(m:ℕ)(e:ℝ):ℝ:=f e*exp (-((m:ℝ)*h)*e)

def samples(f:ℝ→ℝ)(h:ℝ)(m:ℕ):ℝ:=laplace f ((m:ℝ)*h)

lemma sample_summable(f:ℝ→ℝ)(F:Summable f)(P:∀e,0≤f e)(L:∀e<0,f e=0)
    (h:ℝ)(H:0≤h)(m:ℕ):Summable (sampleCell f h m):=by
  apply F.of_nonneg_of_le
  · intro e;exact mul_nonneg (P e) (exp_pos _).le
  · intro e
    by_cases E:e<0
    · simp [sampleCell,L e E]
    · exact mul_le_of_le_one_right (P e) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) H)) (le_of_not_gt E)))

lemma actual_bernstein_expansion(n:ℕ)(k:Fin (n+1))(x:I):
    bernstein n k x=(n.choose k:ℝ)*∑j∈Finset.range (n-(k:ℕ)+1),
       (-1:ℝ)^j*((n-(k:ℕ)).choose j:ℝ)*(x:ℝ)^((k:ℕ)+j):=by
  rw [bernstein_apply,show 1-(x:ℝ)=(-(x:ℝ))+1 by ring,add_pow,mul_assoc,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_pow,mul_one,neg_pow,pow_add]
  ring

lemma transfer_power(h:ℝ)(H:0≤h)(e:ℝ)(E:0≤e)(m:ℕ):
    ((transfer h H e:ℝ)^m)=exp (-((m:ℝ)*h)*e):=by
  rw [transfer_read h H e E,←exp_nat_mul]
  congr 1
  ring

lemma actual_filter_cell_samples(f:ℝ→ℝ)(L:∀e<0,f e=0)(h:ℝ)(H:0≤h)(n:ℕ)(c e:ℝ):
    filteredCell f h H n c e=measuredFilter n c (fun m=>sampleCell f h m e):=by
  by_cases V:e<0
  · simp [filteredCell,measuredFilter,finiteDifference,sampleCell,L e V]
  unfold filteredCell highFilter measuredFilter
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [actual_bernstein_expansion,←mul_assoc,Finset.mul_sum,finiteDifference,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [transfer_power h H e (le_of_not_gt V)]
  unfold sampleCell
  ring

theorem actual_finite_sample_read(f:ℝ→ℝ)(F:Summable f)(P:∀e,0≤f e)(L:∀e<0,f e=0)
    (h:ℝ)(H:0≤h)(n:ℕ)(c:ℝ):
    filteredWeight f h H n c=measuredFilter n c (samples f h):=by
  unfold filteredWeight
  simp_rw [actual_filter_cell_samples f L h H n c]
  unfold measuredFilter finiteDifference
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [tsum_mul_left,Summable.tsum_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [tsum_mul_left]
      rfl
    · intro j _
      exact (sample_summable f F P L h H _).mul_left _
  · intro k _
    exact (summable_sum fun j _=>(sample_summable f F P L h H _).mul_left _).mul_left _

theorem actual_finite_cutoff_error(f:ℝ→ℝ)(F:Summable f)(P:∀e,0≤f e)(L:∀e<0,f e=0)
    (h:ℝ)(H:0<h)(a b:ℝ)(G:a<b)(Z:∀e,a<e→e<b→f e=0)(n:ℕ)(N:n≠0):
    ‖measuredFilter n (threshold h a b) (samples f h)-cutoffWeight f a‖≤
      samples f h 0/(4*(n:ℝ)*transferGap h a b^2):=by
  rw [←actual_finite_sample_read f F P L h H.le n _]
  have E:=actual_cutoff_weight_error f F P L h H a b G Z n N
  simpa [samples,laplace] using E

#print axioms actual_bernstein_expansion
#print axioms actual_finite_sample_read
#print axioms actual_finite_cutoff_error
end AdS5CFT4.SUSY.RadialSpectralInverse
