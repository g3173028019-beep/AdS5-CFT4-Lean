import AdS5CFT4.Localization.DefectFixedRankStrong
/-! The exact finite-rank Laguerre logarithmic derivative is a
positive degree mean. Its true derivative in logarithmic source is
the genuine variance of that finite distribution. This is a global
monotonicity and bound on the measured center-corrected remainder,
not an inference from either endpoint asymptotic. -/
open Real Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.FixedRankDefect
def weight(n k:ℕ)(z:ℝ):ℝ:=coeff n k*z^k
def moment(n r:ℕ)(z:ℝ):ℝ:=∑k∈range (n+1),(k:ℝ)^r*weight n k z
def degreeMean(n:ℕ)(z:ℝ):ℝ:=moment n 1 z/moment n 0 z
def degreeVariance(n:ℕ)(z:ℝ):ℝ:=
  (∑k∈range (n+1),weight n k z*((k:ℝ)-degreeMean n z)^2)/moment n 0 z
lemma mom0(n:ℕ)(z:ℝ):moment n 0 z=associatedAtNeg (n+1) z:=by
  unfold moment weight coeff associatedAtNeg
  simp only [pow_zero,one_mul]
  apply sum_congr rfl
  intro k _
  ring
lemma mom1(n:ℕ)(z:ℝ):moment n 1 z=z*assocSlope (n+1) z:=by
  rw [slope_times]
  unfold moment weight
  simp [mul_assoc]
lemma mom0_pos(n:ℕ){z:ℝ}(Z:0<z):0<moment n 0 z:=by rw [mom0];exact assoc_positive (by omega) Z.le
lemma positive_weight(n:ℕ){z:ℝ}(Z:0<z){k:ℕ}(K:k∈range (n+1)):0<weight n k z:=by
  unfold weight coeff
  apply mul_pos _ (pow_pos Z _)
  apply div_pos _ (by positivity)
  exact_mod_cast Nat.choose_pos (by have :=mem_range.mp K;omega)
lemma moment_jet(n r:ℕ){z:ℝ}(Z:0<z):
    HasDerivAt (moment n r) (moment n (r+1) z/z) z:=by
  unfold moment weight
  rw [sum_div]
  apply HasDerivAt.fun_sum
  intro k _
  have J:=((hasDerivAt_id' z).pow k).const_mul ((k:ℝ)^r*coeff n k)
  convert J using 1
  · funext t;simp [Pi.pow_apply,mul_assoc]
  · cases k with
    | zero=>simp
    | succ k=>
      simp only [Nat.add_sub_cancel, Nat.cast_succ,pow_succ]
      field_simp [Z.ne']
lemma variance_identity(n:ℕ){z:ℝ}(Z:0<z):
    degreeVariance n z=moment n 2 z/moment n 0 z-(degreeMean n z)^2:=by
  have M:moment n 0 z=∑k∈range (n+1),weight n k z:=by simp [moment]
  have P:moment n 1 z=∑k∈range (n+1),(k:ℝ)*weight n k z:=by simp [moment]
  have S:(∑k∈range (n+1),weight n k z*((k:ℝ)-degreeMean n z)^2)=
      moment n 2 z-2*degreeMean n z*moment n 1 z+(degreeMean n z)^2*moment n 0 z:=by
    calc
      _=∑k∈range (n+1),(((k:ℝ)^2*weight n k z-
            (2*degreeMean n z)*((k:ℝ)*weight n k z))+
            (degreeMean n z)^2*weight n k z):=by
        apply sum_congr rfl
        intro k _
        ring
      _=_:=by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←M,←P]
        rfl
  unfold degreeVariance
  rw [S]
  unfold degreeMean
  field_simp [(mom0_pos n Z).ne']
  ring
theorem actual_variance_jet(n:ℕ){z:ℝ}(Z:0<z):
    HasDerivAt (degreeMean n) (degreeVariance n z/z) z:=by
  rw [variance_identity n Z]
  unfold degreeMean
  have J:=(moment_jet n 1 Z).fun_div (moment_jet n 0 Z) (mom0_pos n Z).ne'
  convert J using 1
  field_simp [(mom0_pos n Z).ne',Z.ne']
theorem strict_variance {n:ℕ}(N:0<n){z:ℝ}(Z:0<z):0<degreeVariance n z:=by
  unfold degreeVariance
  apply div_pos _ (mom0_pos n Z)
  apply sum_pos'
  · intro k K
    exact mul_nonneg (positive_weight n Z K).le (sq_nonneg _)
  · by_cases M:degreeMean n z=0
    · have K:1∈range (n+1):=mem_range.mpr (by omega)
      refine ⟨1,K,mul_pos (positive_weight n Z K) ?_⟩
      simp [M]
    · have K:0∈range (n+1):=by simp
      refine ⟨0,K,mul_pos (positive_weight n Z K) ?_⟩
      simpa using sq_pos_of_ne_zero M
theorem mean_strictly_increases{n:ℕ}(N:0<n):StrictMonoOn (degreeMean n) (Ioi 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x X
    exact (actual_variance_jet n X).continuousAt.continuousWithinAt
  · intro x X
    rw [(actual_variance_jet n (by simpa only [interior_Ioi,Set.mem_Ioi] using X)).deriv]
    have Z:0<x:=by simpa only [interior_Ioi,Set.mem_Ioi] using X
    exact div_pos (strict_variance N Z) Z
theorem mean_bounds(n:ℕ){z:ℝ}(Z:0<z):0≤degreeMean n z ∧ degreeMean n z≤n:=by
  unfold degreeMean
  constructor
  · apply div_nonneg _ (mom0_pos n Z).le
    unfold moment
    exact sum_nonneg (fun k K↦mul_nonneg (by positivity) (positive_weight n Z K).le)
  · apply (div_le_iff₀ (mom0_pos n Z)).2
    unfold moment
    rw [mul_sum]
    apply sum_le_sum
    intro k K
    simp only [pow_one,pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp K)) (positive_weight n Z K).le
def residual(n:ℕ)(lam:ℝ):ℝ:=circleResponse (circleSU (n+1)) lam-lam*(n:ℝ)/(16*π^2*(n+1)^2)
lemma residual_mean(n:ℕ){lam:ℝ}(L:0<lam):
    residual n lam=degreeMean n (lam/(4*(n+1:ℕ)))/(2*π^2):=by
  unfold residual degreeMean
  rw [residual_exact n L,mom1,mom0]
theorem actual_residual_bounds(n:ℕ){lam:ℝ}(L:0<lam):
    0≤residual n lam ∧ residual n lam≤(n:ℝ)/(2*π^2):=by
  rw [residual_mean n L]
  have M:=mean_bounds n (show 0<lam/(4*(n+1:ℕ)) by positivity)
  exact ⟨div_nonneg M.1 (by positivity),div_le_div_of_nonneg_right M.2 (by positivity)⟩
theorem actual_residual_increases{n:ℕ}(N:0<n):StrictMonoOn (residual n) (Ioi 0):=by
  intro a A b B AB
  rw [residual_mean n A,residual_mean n B]
  have F:(0:ℝ)<4*(n+1:ℕ):=by positivity
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mean_strictly_increases N (div_pos A F) (div_pos B F) (div_lt_div_of_pos_right AB F)
#print axioms actual_variance_jet
#print axioms actual_residual_bounds
#print axioms actual_residual_increases
end AdS5CFT4.Localization.FixedRankDefect
