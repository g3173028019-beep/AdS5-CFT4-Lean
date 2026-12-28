import AdS5CFT4.Localization.AnnularTracelessMoments
/-! A triangular Gaussian convolution gives the actual SU(N) normalized
single-trace limit before any connected large-rank subtraction. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AnnularCenter

def normalizedMean(n p:ℕ):ℝ:=meanSU n p/(n+2:ℝ)
def semicircleMoment(p:ℕ):ℝ:=semicircle (fun x↦x^p)
def inverseRank(n:ℕ):ℝ:=1/(n+2:ℝ)

theorem inverse_rank_limit:Tendsto inverseRank atTop (𝓝 0):=by
  change Tendsto (fun n:ℕ↦1/(n+2:ℝ)) atTop (𝓝 0)
  simpa [Function.comp_def] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 2)

theorem coefficient_form(n p h:ℕ):
    coefficient (n+2) p h=(p.choose h:ℝ)*inverseRank n^h:=by
  unfold coefficient inverseRank;push_cast;rw [div_pow,one_pow,mul_one_div]

theorem coefficient_decay(p h:ℕ)(H:0<h):
    Tendsto (fun n:ℕ↦coefficient (n+2) p h) atTop (𝓝 0):=by
  simp_rw [coefficient_form]
  simpa [zero_pow H.ne'] using (inverse_rank_limit.pow h).const_mul (p.choose h:ℝ)

theorem unit_mean_limit(p:ℕ):
    Tendsto (fun n:ℕ↦Annular.mean n p/(n+2:ℝ)) atTop (𝓝 (semicircleMoment p)):=by
  have T:=(rankMoment_semicircle p).comp (tendsto_add_atTop_nat 2)
  apply T.congr
  intro n
  rw [Annular.mean_scaled,Function.comp_apply,mul_div_cancel_left₀ _ (by positivity)]

theorem mean_triangular(n p:ℕ):
    normalizedMean n p=Annular.mean n p/(n+2:ℝ)-
      ∑h∈range p,coefficient (n+2) p (h+1)*moment (h+1)*normalizedMean n (p-(h+1)):=by
  rw [mean_expand n p,sum_range_succ',coefficient_zero,moment_zero,one_mul,one_mul,Nat.sub_zero,add_div]
  unfold normalizedMean
  rw [sum_div]
  simp_rw [mul_div_assoc]
  ring

theorem normalized_mean_limit(p:ℕ):Tendsto (fun n:ℕ↦normalizedMean n p) atTop (𝓝 (semicircleMoment p)):=by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    have T:Tendsto (fun n:ℕ↦∑h∈range p,coefficient (n+2) p (h+1)*moment (h+1)*normalizedMean n (p-(h+1))) atTop
      (𝓝 (∑h∈range p,(0:ℝ)*moment (h+1)*semicircleMoment (p-(h+1)))):=by
      apply tendsto_finsetSum
      intro h H
      have K:h<p:=mem_range.mp H
      exact ((coefficient_decay p (h+1) (by omega)).mul_const _).mul (ih (p-(h+1)) (by omega))
    have Q:=(unit_mean_limit p).sub T
    simp only [zero_mul,sum_const_zero,sub_zero] at Q
    exact Q.congr (fun n↦(mean_triangular n p).symm)
#print axioms normalized_mean_limit
end AdS5CFT4.Localization.AnnularCenter
