import AdS5CFT4.Localization.DefectResponse
/-! Fixed finite rank strong limit of the *actual* circle derivative.
The earlier finite-rank log W/λ does not itself determine this
derivative. Here the finite Laguerre polynomial and its exact
derivative are independently normalized by their highest power. -/
open Finset Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.FixedRankDefect
def coeff(n k:ℕ):ℝ:=((n+1).choose (k+1):ℝ)/k.factorial
def normTerms(n:ℕ)(f:ℕ→ℝ)(z:ℝ):ℝ:=∑k∈range (n+1),f k/z^(n-k)
lemma norm_limit(n:ℕ)(f:ℕ→ℝ):Tendsto (normTerms n f) atTop (𝓝 (f n)):=by
  have T:Tendsto (fun z:ℝ↦∑k∈range n,f k/z^(n-k)) atTop (𝓝 0):=by
    have E(k:ℕ)(K:k∈range n):Tendsto (fun z:ℝ↦f k/z^(n-k)) atTop (𝓝 0):=by
      have KK:=mem_range.mp K
      exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    simpa using tendsto_finsetSum (range n) E
  unfold normTerms
  simp_rw [sum_range_succ,Nat.sub_self,pow_zero,div_one]
  simpa using T.add_const (f n)
lemma top_coeff(n:ℕ):coeff n n=1/(n.factorial:ℝ):=by simp [coeff]
lemma ratio_pow{z:ℝ}(Z:0<z){n k:ℕ}(K:k≤n):z^k/z^n=1/z^(n-k):=by
  have E:z^n=z^(n-k)*z^k:=by rw [←pow_add,Nat.sub_add_cancel K]
  rw [E]
  field_simp [Z.ne']
lemma assoc_norm(n:ℕ){z:ℝ}(Z:0<z):
    associatedAtNeg (n+1) z/z^n=normTerms n (coeff n) z:=by
  unfold associatedAtNeg normTerms coeff
  rw [sum_div]
  apply sum_congr rfl
  intro k K
  have E:=ratio_pow Z (Nat.lt_succ_iff.mp (mem_range.mp K))
  field_simp [Z.ne'] at E ⊢
  nlinarith
lemma slope_times(n:ℕ)(z:ℝ):
    z*assocSlope (n+1) z=∑k∈range (n+1),(k:ℝ)*coeff n k*z^k:=by
  unfold assocSlope coeff
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  cases k with
  | zero=>simp
  | succ k=>
    simp only [Nat.add_sub_cancel, Nat.cast_succ,pow_succ]
    ring
lemma slope_norm(n:ℕ){z:ℝ}(Z:0<z):
    z*assocSlope (n+1) z/z^n=normTerms n (fun k↦(k:ℝ)*coeff n k) z:=by
  rw [slope_times,sum_div]
  unfold normTerms
  apply sum_congr rfl
  intro k K
  rw [mul_div_assoc,ratio_pow Z (Nat.lt_succ_iff.mp (mem_range.mp K))]
  ring
lemma exact_ratio_limit(n:ℕ):
    Tendsto (fun z:ℝ↦z*assocSlope (n+1) z/associatedAtNeg (n+1) z)
      atTop (𝓝 (n:ℝ)):=by
  have A:=norm_limit n (fun k↦(k:ℝ)*coeff n k)
  have B:=norm_limit n (coeff n)
  have C:coeff n n≠0:=by rw [top_coeff];positivity
  have T:=A.div B C
  rw [mul_div_cancel_right₀ _ C] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z Z
  change normTerms n (fun k↦(k:ℝ)*coeff n k) z/normTerms n (coeff n) z=_
  rw [←slope_norm n Z,←assoc_norm n Z]
  field_simp [Z.ne',(assoc_positive (by omega:n+1>0) Z.le).ne']
/-- Exact fixed-rank residual after subtracting the linear strong
slope. This follows from the original derivative formula. -/
lemma residual_exact(n:ℕ){lam:ℝ}(L:0<lam):
    circleResponse (circleSU (n+1)) lam-lam*((n:ℝ))/(16*π^2*(n+1)^2)=
      (lam/(4*(n+1:ℕ)))*assocSlope (n+1) (lam/(4*(n+1:ℕ)))/
        associatedAtNeg (n+1) (lam/(4*(n+1:ℕ)))/(2*π^2):=by
  rw [responseSU_subtract (by omega) L,responseU_exact (by omega) L]
  push_cast
  field_simp [pi_ne_zero,(assoc_positive (by omega:n+1>0)
      (show 0≤lam/(4*(n+1:ℕ)) by positivity)).ne']
  <;>ring
theorem actual_fixed_strong(n:ℕ):
    Tendsto (fun lam:ℝ↦circleResponse (circleSU (n+1)) lam-
      lam*(n:ℝ)/(16*π^2*(n+1)^2)) atTop (𝓝 ((n:ℝ)/(2*π^2))):=by
  have A:Tendsto (fun lam:ℝ↦lam/(4*(n+1:ℕ))) atTop atTop:=
    tendsto_id.atTop_div_const (by positivity)
  have T:=((exact_ratio_limit n).comp A).div_const (2*π^2)
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam L
  change (lam/(4*(n+1:ℕ)))*assocSlope (n+1) (lam/(4*(n+1:ℕ)))/
      associatedAtNeg (n+1) (lam/(4*(n+1:ℕ)))/(2*π^2)=_
  exact (residual_exact n L).symm
#print axioms actual_fixed_strong
end AdS5CFT4.Localization.FixedRankDefect
