import AdS5CFT4.Localization.Planar
/-! Moving rank/coupling limit of the actual associated Laguerre
polynomial, now on the entire signed real coupling axis (including
the negative-root region). No analytic continuation of a positive-only
large-rank result is assumed. -/
noncomputable section
open Filter Finset Real
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

def scaledPolynomial(N:ℕ)(u:ℝ):ℝ:=associatedAtNeg N (u/N)/N

theorem scaled_polynomial_series(N:ℕ)(u:ℝ):
    scaledPolynomial N u=∑'k:ℕ,planarRankTerm N k u:=by
  have E:(∑'k:ℕ,planarRankTerm N k u)=∑k∈range N,planarRankTerm N k u:=by
    apply tsum_eq_sum
    intro k hk
    simp only [mem_range,not_lt] at hk
    simp [planarRankTerm,Nat.choose_eq_zero_of_lt (by omega:N < k+1)]
  rw [E,scaledPolynomial,associatedAtNeg,sum_div]
  apply sum_congr rfl
  intro k _
  unfold planarRankTerm
  rw [pow_succ,div_pow]
  ring

lemma rank_factor_bound(N k:ℕ)(N0:0 < N):
    (N.choose (k+1):ℝ)*(1/(N:ℝ))^(k+1) ≤ 1:=by
  have nn:(N:ℝ) ≠ 0:=by exact_mod_cast N0.ne'
  calc
    _ ≤ (N:ℝ)^(k+1)*(1/(N:ℝ))^(k+1):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.choose_le_pow N (k+1)
    _=1:=by rw [←mul_pow];field_simp;simp

lemma signed_bound(N k:ℕ){u R:ℝ}(N0:0 < N)(U:|u| ≤ R)(R0:0 ≤ R):
    ‖planarRankTerm N k u‖ ≤ R^k/k.factorial:=by
  unfold planarRankTerm
  rw [norm_div,norm_natCast,norm_mul,norm_mul,norm_natCast,norm_pow,Real.norm_eq_abs,
    abs_of_nonneg (by positivity:0 ≤ 1/(N:ℝ)),norm_pow,Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _≤1*|u|^k:=mul_le_mul_of_nonneg_right (rank_factor_bound N k N0) (pow_nonneg (abs_nonneg _) _)
    _≤R^k:=by simpa using pow_le_pow_left₀ (abs_nonneg u) U k

theorem signed_moving{ι:Type*}{l:Filter ι}{N:ι → ℕ}{u:ι → ℝ}{x:ℝ}
    (HN:Tendsto N l atTop)(HU:Tendsto u l (𝓝 x)):
    Tendsto (fun i=>scaledPolynomial (N i) (u i)) l (𝓝 (besselRatio x)):=by
  let R:=|x|+1
  have B:∀ᶠ i in l,|u i| ≤ R:=by
    have E:=HU.abs
    exact (E.eventually (gt_mem_nhds (show |x|<R by unfold R;linarith))).mono fun _ E=>E.le
  have F(k:ℕ):Tendsto (fun i=>planarRankTerm (N i) k (u i)) l
      (𝓝 (x^k/((k.factorial:ℝ)*(k+1).factorial))):=by
    have T:=((planarRankTerm_tendsto k 1).comp HN).mul (HU.pow k)
    have E(i:ι):planarRankTerm (N i) k 1*(u i)^k=planarRankTerm (N i) k (u i):=by
      unfold planarRankTerm;simp only [one_pow,mul_one];ring
    simp only [one_pow,one_div] at T
    have J:((k.factorial:ℝ)*(k+1).factorial)⁻¹*x^k=x^k/(k.factorial*(k+1).factorial:ℝ):=by ring
    rw [J] at T
    exact T.congr E
  have H:=tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial R) F
    (show ∀ᶠ i in l,∀k,‖planarRankTerm (N i) k (u i)‖ ≤ R^k/k.factorial by
      filter_upwards [HN.eventually (eventually_gt_atTop (0:ℕ)),B] with i I U k
      exact signed_bound (N i) k I U (by unfold R;positivity))
  simpa only [←scaled_polynomial_series,besselRatio] using H

#print axioms scaled_polynomial_series
#print axioms signed_moving
end AdS5CFT4.Localization.WilsonZeros
