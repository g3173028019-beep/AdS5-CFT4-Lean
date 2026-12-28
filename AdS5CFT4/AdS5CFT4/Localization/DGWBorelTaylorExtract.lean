import AdS5CFT4.Localization.DGWBorelRemainder
/-! The globally bounded extracted rational remainder coefficients are
exactly the genuine translated-numerator Taylor coefficients. The
identification uses actual convergence of a shifted Taylor series at
zero, not simply formal coefficient comparison. -/
noncomputable section
open Real Finset Polynomial Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.DGWRankPolynomial

theorem term_half_summable {n:ℕ}(N:2≤n)(k:ℕ):
    Summable (fun j:ℕ↦|TaylorCoeff n (j+k)| *(1/2:ℝ)^j):=by
  have H:= (actual_B_series N (t:=1/2) (by norm_num)).summable.norm
  have S:Summable (fun j:ℕ↦|TaylorCoeff n j| *(1/2:ℝ)^j):=by
    simpa [Real.norm_eq_abs,abs_mul,abs_pow] using H
  have A:Summable (fun j:ℕ↦|TaylorCoeff n (j+k)| *(1/2:ℝ)^(j+k)):=
    (summable_nat_add_iff k).2 S
  convert A.mul_right ((1/2:ℝ)^k)⁻¹ using 1
  funext j
  rw [pow_add]
  field_simp

theorem tail_limit {n:ℕ}(N:2≤n)(k:ℕ):
    Tendsto (fun t:ℝ↦∑'j,TaylorCoeff n (j+k)*t^j) (𝓝[≠] 0)
      (𝓝 (TaylorCoeff n k)):=by
  have T:=tendsto_tsum_of_dominated_convergence (term_half_summable N k)
    (fun j↦(show ContinuousAt (fun t:ℝ↦TaylorCoeff n (j+k)*t^j) 0 from by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))) ?_
  · have E:(∑'j:ℕ,TaylorCoeff n (j+k)*(0:ℝ)^j)=TaylorCoeff n k:=by
      rw [tsum_eq_single 0]
      · simp
      · intro j J;simp [zero_pow J]
    simpa only [E] using T
  · filter_upwards [(show ∀ᶠt:ℝ in 𝓝[≠] 0,t∈Metric.ball (0:ℝ) (1/2:ℝ) from nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/2)))] with t P
    intro j
    have A:|t|≤(1/2:ℝ):=by
      have H:dist t 0<1/2:=P
      simpa [Real.dist_eq] using H.le
    simp only [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) A _) (abs_nonneg _)

theorem rem_HasSum {n:ℕ}(N:2≤n)(k:ℕ):
    ∀{t:ℝ},|t|<1→HasSum (fun j:ℕ↦TaylorCoeff n (j+k)*t^j) (rem n k t):=by
  induction k with
  |zero=>intro t T;simpa [rem,peel,B] using actual_B_series N T
  |succ k ih=>
    have E:extract n k=TaylorCoeff n k:=by
      have A:= (ih (t:=0) (by norm_num)).tsum_eq
      rw [tsum_eq_single 0] at A
      · simpa [rem_zero] using A.symm
      · intro j J;simp [zero_pow J]
    have H:∀{t:ℝ},|t|<1→t≠0→HasSum (fun j:ℕ↦TaylorCoeff n (j+(k+1))*t^j) (rem n (k+1) t):=by
      intro t T Z
      -- Remove the constant coefficient, then divide by the genuine nonzero t.
      have F:HasSum (fun j:ℕ↦TaylorCoeff n (j+1+k)*t^(j+1)) (rem n k t-extract n k):=by
        -- The tail sum is summable and its value is fixed by the full sum.
        have U:= ((summable_nat_add_iff 1).2 (ih T).summable).hasSum
        have V:= ((ih T).summable.sum_add_tsum_nat_add 1)
        rw [(ih T).tsum_eq] at V
        simp only [sum_range_one,pow_zero,one_mul,mul_one,zero_add,←E] at V
        convert U using 1
        linarith
      have G:=F.mul_left t⁻¹
      have R:=rem_step n k (show t≠ -1 by intro C;subst t;norm_num at T)
      convert G using 1
      · funext j
        rw [show j+(k+1)=j+1+k by omega,pow_succ]
        field_simp [Z]
      · field_simp [Z]
        linear_combination -R
    have Zlim:=tail_limit N (k+1)
    have B:= (rem_cont n (k+1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
    have F:(fun t:ℝ↦∑'j,TaylorCoeff n (j+(k+1))*t^j)=ᶠ[𝓝[≠] 0] rem n (k+1):=by
      filter_upwards [(show ∀ᶠt:ℝ in 𝓝[≠] 0,t∈Metric.ball (0:ℝ) 1 from nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1))),
        self_mem_nhdsWithin] with t A C
      exact (H (by simpa [Metric.mem_ball,Real.dist_eq] using A) C).tsum_eq
    have V:rem n (k+1) 0=TaylorCoeff n (k+1):=tendsto_nhds_unique_of_eventuallyEq Zlim B F |>.symm
    intro t T
    by_cases S:t=0
    · subst t
      rw [V]
      have J:HasSum (fun j:ℕ↦TaylorCoeff n (j+(k+1))*(0:ℝ)^j) (TaylorCoeff n (0+(k+1))*(0:ℝ)^0):=
        hasSum_single 0 (fun j J↦by simp [zero_pow J])
      simpa using J
    · exact H T S

theorem extract_eq{n:ℕ}(N:2≤n)(k:ℕ):extract n k=TaylorCoeff n k:=by
  have A:=(rem_HasSum N k (t:=0) (by norm_num)).tsum_eq
  rw [tsum_eq_single 0] at A
  · simpa [rem_zero] using A.symm
  · intro j J;simp [zero_pow J]

#print axioms rem_HasSum
#print axioms extract_eq
end AdS5CFT4.Localization.DGWRankPolynomial
