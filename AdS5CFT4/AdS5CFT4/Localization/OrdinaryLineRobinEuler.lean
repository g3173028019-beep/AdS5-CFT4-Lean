import AdS5CFT4.Localization.OrdinaryLineRobinGaussian
/-! Actual finite nonzero-mode Robin Gaussian determinant has a
logarithmic UV counterterm. Evaluate its sharp-cutoff finite
part by Euler's real GammaSeq limit, not an exchange of a large
κ limit with an infinite divergent determinant. The same
mathematical Euler lemma was previously checked for the
Virasoro amplitude, but no scattering model is imported here. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.OrdinaryLine.Robin

def cutoff(κ:ℝ)(M:ℕ):ℝ:=∑j∈range (M+1),log (1+κ/((j:ℝ)+1))
theorem log_seq{a:ℝ}(A:0<a){M:ℕ}(N:0<M):
    log (GammaSeq a M)=a*log M+log (M.factorial)-∑j∈range (M+1),log (a+j):=by
  have H:(0:ℝ)<M:=by exact_mod_cast N
  have F:(0:ℝ)<M.factorial:=by positivity
  have D:0<∏j∈range (M+1),(a+(j:ℝ)):=prod_pos (fun j _=>by positivity)
  unfold GammaSeq
  rw [log_div (mul_pos (rpow_pos_of_pos H _) F).ne' D.ne',log_mul (rpow_pos_of_pos H _).ne' F.ne',
    log_rpow H,log_prod (fun j _=>by positivity)]

theorem cutoff_exact{κ:ℝ}(K:0≤κ){M:ℕ}(N:0<M):
    cutoff κ M-κ*log M=log (GammaSeq 1 M)-log (GammaSeq (1+κ) M):=by
  have E(j:ℕ):log (1+κ/((j:ℝ)+1))=log (1+κ+j)-log (1+j):=by
    have A:(j:ℝ)+1≠0:=by positivity
    rw [show 1+κ/((j:ℝ)+1)=(1+κ+j)/(1+j) by field_simp [A,show 1+(j:ℝ)≠0 by positivity];ring,
      log_div (by positivity) (by positivity)]
  simp_rw [cutoff,E]
  rw [sum_sub_distrib,log_seq (by norm_num) N,log_seq (by positivity) N]
  ring

theorem cutoff_limit{κ:ℝ}(K:0≤κ):
    Tendsto (fun M:ℕ=>cutoff κ M-κ*log M) atTop (𝓝 (-log (Gamma (1+κ)))):=by
  have H:=((GammaSeq_tendsto_Gamma (1:ℝ)).log (Gamma_pos_of_pos (by norm_num:0<(1:ℝ))).ne').sub
    ((GammaSeq_tendsto_Gamma (1+κ)).log (Gamma_pos_of_pos (by positivity)).ne')
  have J:Tendsto (fun M:ℕ=>log (GammaSeq 1 M)-log (GammaSeq (1+κ) M))
      atTop (𝓝 (-log (Gamma (1+κ)))):=by simpa [Gamma_one] using H
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M N
  exact (cutoff_exact K N).symm

theorem measured_finite_part{T κ:ℝ}(P:0<T)(K:0≤κ):
    Tendsto (fun M:ℕ=>finiteFree (M+1) T κ-5*κ*log M) atTop
      (𝓝 (-5*log (Gamma (1+κ)))):=by
  have H:∀M:ℕ,finiteFree (M+1) T κ-5*κ*log M=5*(cutoff κ M-κ*log M):=by
    intro M;rw [true_finite_free _ P K,cutoff];ring
  simp_rw [H]
  convert (cutoff_limit K).const_mul 5 using 1
  ring

/-- An explicit finite part convention including the separately
given local subtraction and zero-mode comparison to the
Dirichlet endpoint, corresponding to BG-T Eq.(4.28). -/
def schemeOffset(κ:ℝ):ℝ:=5*κ*(log κ-1)+5/2*log (2*π*κ)
def relativeCutoff(T κ:ℝ)(M:ℕ):ℝ:=finiteFree (M+1) T κ-5*κ*log M+schemeOffset κ
theorem finite_scheme_limit{T κ:ℝ}(P:0<T)(K:0<κ):
    Tendsto (relativeCutoff T κ) atTop
      (𝓝 (5*κ*(log κ-1)-5*log (Gamma (1+κ))+5/2*log (2*π*κ))) :=by
  have H:=(measured_finite_part P K.le).add_const (schemeOffset κ)
  have E:5*κ*(log κ-1)-5*log (Gamma (1+κ))+5/2*log (2*π*κ)=
    -5*log (Gamma (1+κ))+schemeOffset κ:=by unfold schemeOffset;ring
  rw [E]
  exact H

#print axioms cutoff_exact
#print axioms measured_finite_part
#print axioms finite_scheme_limit
end AdS5CFT4.Localization.OrdinaryLine.Robin
