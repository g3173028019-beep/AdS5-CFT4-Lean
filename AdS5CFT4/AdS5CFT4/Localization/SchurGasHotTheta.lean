import AdS5CFT4.Localization.SchurGasHotPauli
import AdS5CFT4.Localization.SchurGasTheta
/-! # Physical Schur normalization at fixed finite rank
The supplied elliptic Cauchy identity of arXiv:1507.08659 relates
I_U(N) to its canonical gas by q^(−N²/4)/Δ_N. This file checks the
actual theta ratio tends to one by positive sum comparison only.
The decoupled center U(1) identification is a separate physical
input; the resulting SU(N) quotient limit is exact mathematics.
Here r=e^(−β), q=r². No joint large-N limit or ordinary thermal
partition-index identification is used. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
theorem theta_sandwich{q:ℝ}(Q:0<q)(Q1:q<1):
    theta3R q-1≤2*theta2R q ∧ 2*theta2R q≤theta3R q+1:=by
  have A:=theta2_sum Q Q1
  have B:=theta3_sum Q Q1
  have S:Summable (fun n:ℕ↦q^(n^2)):=by
    apply (summable_nat_add_iff 1).mp
    simpa using B
  have E:(∑'n:ℕ,q^(n^2))=1+(∑'n:ℕ,q^((n+1)^2)):=by
    simpa using S.tsum_eq_zero_add
  have L: (∑'n:ℕ,q^((n+1)^2))≤theta2R q:=by
    exact B.tsum_le_tsum (fun n↦pow_le_pow_of_le_one Q.le Q1.le (by nlinarith : n*(n+1)≤(n+1)^2)) A
  have U:theta2R q≤∑'n:ℕ,q^(n^2):=by
    exact A.tsum_le_tsum (fun n↦pow_le_pow_of_le_one Q.le Q1.le (by nlinarith : n^2≤n*(n+1))) S
  unfold theta3R
  constructor <;> linarith only [L,U,E]
theorem hot_q_one:Tendsto (fun b:ℝ↦(exp (-b))^2) (𝓝[>] 0) (𝓝 1):=by
  have A:Continuous (fun b:ℝ↦(exp (-b))^2):=by fun_prop
  simpa using (A.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
theorem theta3_diverges:Tendsto (fun b:ℝ↦theta3R ((exp (-b))^2)) (𝓝[>] 0) atTop:=by
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨k,K⟩:=exists_nat_gt (max M 0+1)
  have C:Continuous (fun b:ℝ↦∑n∈range k,((exp (-b))^2)^((n+1)^2)):=by
    fun_prop
  have L:Tendsto (fun b:ℝ↦∑n∈range k,((exp (-b))^2)^((n+1)^2)) (𝓝[>] 0) (𝓝 (k:ℝ)):=by
    have H:=C.continuousAt (x:=0)
    simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  have E:(max M 0+1:ℝ)<k:=K
  have J: (M-1)/2 < k:=by
    linarith [le_max_left M 0,le_max_right M 0]
  filter_upwards [L.eventually (eventually_gt_nhds J),self_mem_nhdsWithin] with b B B0
  have P:0<b:=B0
  have Q:0<(exp (-b))^2:=by positivity
  have Q1:(exp (-b))^2<1:=pow_lt_one₀ (hot_r_pos b).le (hot_r_lt P) (by decide)
  have H:∑n∈range k,((exp (-b))^2)^((n+1)^2)≤∑'n:ℕ,((exp (-b))^2)^((n+1)^2):=
    (theta3_sum Q Q1).sum_le_tsum _ (fun n _↦by positivity)
  unfold theta3R
  linarith
theorem hot_theta_ratio:Tendsto (fun b:ℝ↦2*theta2R ((exp (-b))^2)/theta3R ((exp (-b))^2)) (𝓝[>] 0) (𝓝 1):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have H:= (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp theta3_diverges
  apply squeeze_zero' (Eventually.of_forall (fun _↦dist_nonneg)) _ H
  filter_upwards [self_mem_nhdsWithin] with b B
  have P:0<b:=B
  have Q:0<(exp (-b))^2:=by positivity
  have Q1:(exp (-b))^2<1:=pow_lt_one₀ (hot_r_pos b).le (hot_r_lt P) (by decide)
  have J:=theta_sandwich Q Q1
  have D:=theta3_pos Q
  rw [Real.dist_eq,div_sub_one D.ne',abs_div,abs_of_pos D]
  change _≤(theta3R ((exp (-b))^2))⁻¹
  rw [inv_eq_one_div]
  apply div_le_div_of_nonneg_right _ D.le
  exact abs_le.mpr (by constructor <;>linarith [J.1,J.2])
theorem hot_delta:Tendsto (fun b:ℝ↦oddDelta (exp (-b))) (𝓝[>] 0) (𝓝 1):=by
  have C:Continuous (fun b:ℝ↦sqrt (exp (-b))):=by fun_prop
  have H:Tendsto (fun b:ℝ↦sqrt (exp (-b))) (𝓝[>] 0) (𝓝 1):=by
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have J:=H.mul hot_theta_ratio
  have K:Tendsto (fun b:ℝ↦sqrt (exp (-b)) * (2*theta2R ((exp (-b))^2)/theta3R ((exp (-b))^2))) (𝓝[>] 0) (𝓝 1):=by simpa using J
  apply K.congr
  intro b;unfold oddDelta;ring
def rankDelta(n:ℕ)(r:ℝ):ℝ:=if n%2=0 then 1 else oddDelta r
theorem hot_rankDelta(n:ℕ):Tendsto (fun b:ℝ↦rankDelta n (exp (-b))) (𝓝[>] 0) (𝓝 1):=by
  by_cases H:n%2=0
  · simpa [rankDelta,H] using (tendsto_const_nhds (x:=(1:ℝ)))
  · simpa [rankDelta,H] using hot_delta
/-- The physical U(N) formula with q=r², q^{N²/4}=e^{−β N²/2}. -/
def hotIndexU(n:ℕ)(b:ℝ):ℝ:=
    spectralCanonical n (exp (-b))/(exp (-b*(n:ℝ)^2/2)*rankDelta n (exp (-b)))
/-- The physical SU(N) formula uses the independent exact center
decoupling I_U(N)=I_SU(N) I_U(1) as a supplied dictionary. -/
def hotIndexSU(n:ℕ)(b:ℝ):ℝ:=hotIndexU n b/hotIndexU 1 b
theorem hot_index_U(n:ℕ):
    Tendsto (fun b:ℝ↦b^n*hotIndexU n b) (𝓝[>] 0) (𝓝 ((π/4)^n/n.factorial)):=by
  have C:Continuous (fun b:ℝ↦exp (-b*(n:ℝ)^2/2)):=by fun_prop
  have H:Tendsto (fun b:ℝ↦exp (-b*(n:ℝ)^2/2)) (𝓝[>] 0) (𝓝 1):=by
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have D:=H.mul (hot_rankDelta n)
  have J:=(hot_canonical n).div D (by norm_num : (1:ℝ)*1≠0)
  have K:Tendsto ((fun b:ℝ↦b^n*spectralCanonical n (exp (-b))) / (fun b:ℝ↦exp (-b*(n:ℝ)^2/2)*rankDelta n (exp (-b)))) (𝓝[>] 0) (𝓝 ((π/4)^n/n.factorial)):=by simpa only [mul_one,div_one] using J
  apply K.congr
  intro b
  change (b^n*spectralCanonical n (exp (-b)))/(exp (-b*(n:ℝ)^2/2)*rankDelta n (exp (-b)))=b^n*hotIndexU n b
  unfold hotIndexU
  ring
theorem hot_index_SU(n:ℕ):
    Tendsto (fun b:ℝ↦b^n*hotIndexSU (n+1) b) (𝓝[>] 0) (𝓝 ((π/4)^n/(n+1).factorial)):=by
  have A:=hot_index_U (n+1)
  have U:Tendsto (fun b:ℝ↦b*hotIndexU 1 b) (𝓝[>] 0) (𝓝 (π/4)):=by
    simpa using hot_index_U 1
  have J:=A.div U (by positivity : π/4≠0)
  have E:((π/4)^(n+1)/(n+1).factorial)/(π/4)=(π/4)^n/(n+1).factorial:=by
    rw [pow_succ,mul_div_assoc'];field_simp [Real.pi_ne_zero]
  rw [E] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with b B
  have P:0<b:=B
  have Q:0<(exp (-b))^2:=by positivity
  have Q1:(exp (-b))^2<1:=pow_lt_one₀ (hot_r_pos b).le (hot_r_lt P) (by decide)
  have D:0<rankDelta 1 (exp (-b)):=by
    simp only [rankDelta,show 1%2≠0 by decide,if_false,oddDelta]
    exact div_pos (mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr (hot_r_pos b))) (theta2_pos Q Q1)) (theta3_pos Q)
  have K:hotIndexU 1 b≠0:=div_ne_zero (canonical_positive 1 (hot_r_pos b) (hot_r_lt P)).ne' (mul_ne_zero (exp_pos _).ne' D.ne')
  unfold hotIndexSU
  change (b^(n+1)*hotIndexU (n+1) b)/(b*hotIndexU 1 b)=b^n*(hotIndexU (n+1) b/hotIndexU 1 b)
  rw [pow_succ]
  field_simp [P.ne',K] <;> ring
#print axioms theta3_diverges
#print axioms hot_theta_ratio
#print axioms hot_index_U
#print axioms hot_index_SU
end AdS5CFT4.Localization.SchurGas
