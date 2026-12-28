import AdS5CFT4.Localization.DGWRankBorelBounds
import AdS5CFT4.Localization.MassKernel
/-! # Actual Gaussian Borel series at general rank
The weak-coupling limits are dominated on the entire radial half-line
and on the whole integer winding sum. A bounded continuous rational
residual is factored from the exact Q_N kernel before taking limits.
The endpoint is a nonconstant vertical contribution, not an assertion
about the full Fourier average without proving its missing moments.
-/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWRankBorel
open DGWRankPolynomial DGWRankBorelBounds MassKernel
abbrev mu:Measure ℝ:=volume.restrict (Ioi 0)
def w(k:ℕ)(r:ℝ):ℝ:=2*r^(2*k)*exp (-r^2)
def m(k:ℕ):ℝ:=∫r,w k r ∂mu
theorem w_nn(k:ℕ)(r:ℝ):0 ≤ w k r:=by unfold w;rw [pow_mul];positivity
theorem w_i(k:ℕ):Integrable (w k) mu:=by
  have G:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(2:ℝ)) (s:=((2*k:ℕ):ℝ))
    (by linarith [Nat.cast_nonneg (α:=ℝ) (2*k)]) (by norm_num) (by norm_num : 0<(1:ℝ))
  simp only [rpow_natCast,rpow_two,neg_mul,one_mul] at G
  have E:(fun r ↦w k r)=(fun r ↦2*(r^(2*k)*exp (-r^2))) := by funext r;unfold w;ring
  change Integrable (fun r ↦w k r) mu
  rw [E]
  exact G.const_mul _
theorem exact_m(k:ℕ):m k=Gamma ((k:ℝ)+1/2):=by
  have G:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((2*k:ℕ):ℝ)) (b:=1)
    (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*k)]) (by norm_num)
  have E:(((2*k:ℕ):ℝ)+1)/2=(k:ℝ)+1/2:=by push_cast;ring
  rw [E,one_rpow] at G
  simp only [rpow_natCast,rpow_two,neg_mul,one_mul] at G
  unfold m w
  simp_rw [mul_assoc]
  rw [integral_const_mul,G]
  ring
theorem m_nn(k:ℕ):0 ≤ m k:=integral_nonneg (w_nn k)
theorem m1:m 1=sqrt π/2:=by
  rw [exact_m];norm_num
  rw [show (3/2:ℝ)=1/2+1 by ring,Gamma_add_one (by norm_num),Gamma_one_half_eq];ring
theorem m2:m 2=3*sqrt π/4:=by
  rw [exact_m];norm_num
  rw [show (5/2:ℝ)=3/2+1 by ring,Gamma_add_one (by norm_num),show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq];ring
def radial(q:ℝ→ℝ)(k j:ℕ)(s:ℝ):ℝ:=∫r,w k r*q (s*r^2/(p j)^2) ∂mu
theorem radial_i {q:ℝ→ℝ}{C:ℝ}(Q:Measurable q)(K:∀t ≥ 0,|q t|≤C)(k j:ℕ){s:ℝ}(S:0 ≤ s):
    Integrable (fun r ↦w k r*q (s*r^2/(p j)^2)) mu:=by
  apply ((w_i k).const_mul C).mono' (by apply Measurable.aestronglyMeasurable;unfold w;fun_prop)
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (w_nn k r),mul_comm C]
  exact mul_le_mul_of_nonneg_left (K _ (by positivity)) (w_nn k r)
theorem radial_bound {q:ℝ→ℝ}{C:ℝ}(Q:Measurable q)(K:∀t ≥ 0,|q t|≤C)(k j:ℕ){s:ℝ}(S:0 ≤ s):
    |radial q k j s|≤C*m k:=by
  unfold radial
  apply (abs_integral_le_integral_abs).trans
  calc _≤∫r,C*w k r ∂mu:=by
         apply integral_mono (radial_i Q K k j S).abs ((w_i k).const_mul C)
         intro r;dsimp;rw [abs_mul,abs_of_nonneg (w_nn k r),mul_comm C]
         exact mul_le_mul_of_nonneg_left (K _ (by positivity)) (w_nn k r)
       _=_:=by rw [integral_const_mul,m]
theorem radial_limit {q:ℝ→ℝ}{C:ℝ}(Q:Measurable q)(Qc:ContinuousAt q 0)(K:∀t ≥ 0,|q t|≤C)(k j:ℕ):
    Tendsto (radial q k j) (𝓝[>] (0:ℝ)) (𝓝 (m k*q 0)):=by
  have A:=tendsto_integral_filter_of_dominated_convergence (μ:=mu) (l:=𝓝[>] (0:ℝ))
    (F:=fun s r ↦w k r*q (s*r^2/(p j)^2)) (f:=fun r ↦w k r*q 0)
    (fun r ↦C*w k r)
    (Eventually.of_forall (fun s ↦(by apply Measurable.aestronglyMeasurable;unfold w;fun_prop)))
    ?_ ((w_i k).const_mul C) ?_
  · rw [show (∫r,w k r*q 0 ∂mu)=m k*q 0 by simp [m,integral_mul_const]] at A
    exact A
  · filter_upwards [self_mem_nhdsWithin] with s S
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (w_nn k r),mul_comm C]
    exact mul_le_mul_of_nonneg_left (K _ (by have := S.out;positivity)) (w_nn k r)
  · filter_upwards with r
    have D:ContinuousAt (fun s:ℝ ↦s*r^2/(p j)^2) 0:=by fun_prop
    have E: (fun s:ℝ ↦s*r^2/(p j)^2) 0=0:=by simp
    have Qc':ContinuousAt q ((fun s:ℝ ↦s*r^2/(p j)^2) 0):=by rwa [E]
    have F:ContinuousAt (fun s:ℝ ↦q (s*r^2/(p j)^2)) 0:=ContinuousAt.comp (f:=fun s:ℝ ↦s*r^2/(p j)^2) (x:=0) (g:=q) Qc' D
    have T:Tendsto (fun s:ℝ ↦q (s*r^2/(p j)^2)) (𝓝[>] (0:ℝ)) (𝓝 (q 0)):=by
      simpa only [zero_mul,zero_div] using F.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    exact T.const_mul (w k r)
def series(q:ℝ→ℝ)(k:ℕ)(s:ℝ):ℝ:=(2/sqrt π)*∑'j,radial q k j s/(p j)^(2*k+1)
theorem sm {q:ℝ→ℝ}{C:ℝ}(Q:Measurable q)(K:∀t ≥ 0,|q t|≤C){k:ℕ}(L:1 ≤ k){s:ℝ}(S:0 ≤ s):
    Summable (fun j ↦radial q k j s/(p j)^(2*k+1)):=by
  apply Summable.of_norm_bounded ((sum_moment (by omega : 1 < 2*k+1)).mul_left (C*m k))
  intro j
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos (p_pos j) _),←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (radial_bound Q K k j S) (pow_nonneg (p_pos j).le _)
theorem series_limit {q:ℝ→ℝ}{C:ℝ}(Q:Measurable q)(Qc:ContinuousAt q 0)(K:∀t ≥ 0,|q t|≤C){k:ℕ}(L:1 ≤ k):
    Tendsto (series q k) (𝓝[>] (0:ℝ)) (𝓝 ((2/sqrt π)*(m k*q 0)*moment (2*k+1))) :=by
  have H:Tendsto (fun s ↦∑'j,radial q k j s/(p j)^(2*k+1)) (𝓝[>] (0:ℝ))
      (𝓝 (∑'j,(m k*q 0)/(p j)^(2*k+1))):=by
    apply tendsto_tsum_of_dominated_convergence ((sum_moment (by omega : 1 < 2*k+1)).mul_left (C*m k))
      (fun j ↦(radial_limit Q Qc K k j).div_const _)
    filter_upwards [self_mem_nhdsWithin] with s S j
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos (p_pos j) _),←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (radial_bound Q K k j S.out.le) (pow_nonneg (p_pos j).le _)
  have E:(∑'j,(m k*q 0)/(p j)^(2*k+1))=(m k*q 0)*moment (2*k+1):=by
    unfold moment;rw [←tsum_mul_left];congr 1;funext j;ring
  rw [E] at H
  unfold series
  have T:=H.const_mul (2/sqrt π)
  convert T using 2 <;>ring
theorem first {n:ℕ}(N:2 ≤ n):
    Tendsto (series (q1 n) 1) (𝓝[>] (0:ℝ)) (𝓝 (b1 n*moment 3)):=by
  have H:=series_limit (q:=q1 n) (C:=DGWRankLattice.coefficientMass n) (by unfold q1;fun_prop) (q1_cont n)
    (fun t T ↦q1_bound N T) (by decide : 1 ≤ 1)
  rw [m1,q1_zero N] at H
  convert H using 2
  field_simp [(sqrt_pos.2 pi_pos).ne'] <;>ring
theorem second {n:ℕ}(N:2 ≤ n):
    Tendsto (series (q2 n) 2) (𝓝[>] (0:ℝ)) (𝓝 ((3/2)*b2 n*moment 5)):=by
  have H:=series_limit (q:=q2 n) (C:=M2 n) (by unfold q2;fun_prop) (q2_cont n)
    (fun t T ↦q2_bound N T) (by decide : 1 ≤ 2)
  rw [m2,q2_zero N] at H
  convert H using 2
  field_simp [(sqrt_pos.2 pi_pos).ne'] <;>ring
#print axioms series_limit
#print axioms first
#print axioms second
end AdS5CFT4.Localization.DGWRankBorel
