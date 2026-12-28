import AdS5CFT4.Localization.RankJumpMPPower
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
/-! The filled sea is a weighted Cesaro average of true orbitals,
not a single large-degree orbital. All powers have an elementary
Riemann-integral squeeze and no uniform approximate Taylor step. -/
noncomputable section
open Finset Filter Set Real
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpMP

def powerMean(p N:ℕ):ℝ:=
    (∑j∈range N,((j:ℝ)+1)^p)/(N:ℝ)^(p+1)

lemma shifted_sum(p N:ℕ):
    (∑j∈range N,((j:ℝ)+1)^p)=
      (∑j∈range N,(j:ℝ)^p)+(N:ℝ)^p-(0:ℝ)^p:=by
  induction N with
  | zero=>simp
  | succ N IH=>rw [sum_range_succ,sum_range_succ,IH];push_cast;ring

lemma integral_sandwich(p N:ℕ):
    (∑j∈range N,(j:ℝ)^p) ≤ (N:ℝ)^(p+1)/((p:ℝ)+1) ∧
    (N:ℝ)^(p+1)/((p:ℝ)+1) ≤ (∑j∈range N,((j:ℝ)+1)^p):=by
  have H:MonotoneOn (fun x:ℝ=>x^p) (Icc (0:ℝ) (0+(N:ℝ))):=by
    intro x X y Y L
    exact pow_le_pow_left₀ X.1 L _
  have A:=H.sum_le_integral (a:=N)
  have B:=H.integral_le_sum (a:=N)
  rw [zero_add,integral_pow,zero_pow (by omega:p+1 ≠ 0),sub_zero] at A B
  simp only [zero_add,Nat.cast_add,Nat.cast_one] at A B
  exact ⟨A,B⟩

lemma powerMean_bounds(p N:ℕ)(H:0 < N):
    (1:ℝ)/((p:ℝ)+1) ≤ powerMean p N ∧
      powerMean p N ≤ 1/((p:ℝ)+1)+(N:ℝ)⁻¹:=by
  have Q:0 < (N:ℝ):=by exact_mod_cast H
  have Z:0 < (N:ℝ)^(p+1):=pow_pos Q _
  have S:=integral_sandwich p N
  constructor
  · unfold powerMean
    apply (le_div_iff₀ Z).2
    rw [div_mul_eq_mul_div,one_mul]
    exact S.2
  · unfold powerMean
    apply (div_le_iff₀ Z).2
    rw [add_mul,div_mul_eq_mul_div,one_mul,pow_succ]
    have E:(N:ℝ)⁻¹*((N:ℝ)^p*N)=(N:ℝ)^p:=by field_simp [Q.ne']
    rw [E,shifted_sum]
    rw [pow_succ] at S
    linarith [S.1,pow_nonneg (by norm_num:(0:ℝ) ≤ 0) p]

theorem powerMean_limit(p:ℕ):
    Tendsto (powerMean p) atTop (𝓝 (1/((p:ℝ)+1))):=by
  have H: Tendsto (fun N:ℕ=> (N:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have U:=H.const_add (1/((p:ℝ)+1))
  rw [add_zero] at U
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n H
    exact (powerMean_bounds p n H).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n H
    exact (powerMean_bounds p n H).2

def weightedMean(p:ℕ)(u:ℕ → ℝ)(N:ℕ):ℝ:=
    (∑j∈range N,((j:ℝ)+1)^p*u j)/(N:ℝ)^(p+1)

lemma error_bound(p:ℕ)(u:ℕ → ℝ)(L:ℝ)(N:ℕ)(H:0 < N):
    |weightedMean p u N-L*powerMean p N| ≤ (N:ℝ)⁻¹*∑j∈range N,|u j-L|:=by
  have Q:0 < (N:ℝ):=by exact_mod_cast H
  have Z:0 < (N:ℝ)^(p+1):=pow_pos Q _
  have E:weightedMean p u N-L*powerMean p N=
      (∑j∈range N,((j:ℝ)+1)^p*(u j-L))/(N:ℝ)^(p+1):=by
    unfold weightedMean powerMean
    rw [show L*((∑j∈range N,((j:ℝ)+1)^p)/(N:ℝ)^(p+1))=
      (∑j∈range N,((j:ℝ)+1)^p*L)/(N:ℝ)^(p+1) by rw [←mul_div_assoc,mul_sum];simp only [mul_comm L]]
    rw [←sub_div,←sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro j J;ring
  rw [E,abs_div,abs_of_pos Z]
  apply (div_le_iff₀ Z).2
  rw [pow_succ]
  have K:(N:ℝ)⁻¹*(∑j∈range N,|u j-L|)*((N:ℝ)^p*N)=
      (N:ℝ)^p*(∑j∈range N,|u j-L|):=by field_simp [Q.ne'] <;> ring
  rw [K,mul_sum]
  calc
    _ ≤ ∑j∈range N,|((j:ℝ)+1)^p*(u j-L)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro j J
      rw [abs_mul,abs_of_nonneg (by positivity:0≤((j:ℝ)+1)^p)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show j+1≤N from Nat.succ_le_of_lt (mem_range.mp J))

theorem weightedMean_limit(p:ℕ){u:ℕ → ℝ}{L:ℝ}(H:Tendsto u atTop (𝓝 L)):
    Tendsto (weightedMean p u) atTop (𝓝 (L/((p:ℝ)+1))):=by
  have E:=((H.sub_const L).abs)
  simp only [sub_self,abs_zero] at E
  have A:=E.cesaro
  have B:Tendsto (fun N:ℕ=>weightedMean p u N-L*powerMean p N) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ A
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
    simpa [Real.norm_eq_abs] using error_bound p u L N N0
  have C:=B.add ((powerMean_limit p).const_mul L)
  simp only [zero_add, mul_one_div] at C
  apply C.congr
  intro N
  ring

#print axioms powerMean_limit
#print axioms weightedMean_limit
end AdS5CFT4.Localization.RankJumpMP
