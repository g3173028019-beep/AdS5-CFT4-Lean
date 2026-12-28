import AdS5CFT4.SUSY.IndexSmallTail
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-! Uniform low-order error control on the entire compact rank-two
holonomy domain, with the actual absolutely convergent PE exponent. -/
noncomputable section
namespace AdS5CFT4.SUSY.IndexSmall
open IndexHaar IndexCardy MeasureTheory Set Filter
open scoped Topology
open AdS4CFT3.D4FluxIndexHaarProjection
def rr(t:ℂ):ℂ:=(-6+9*t-2*t^2+3*t^3-6*t^4+2*t^5)/(1-t^3)^2
lemma rr_cont {t:ℂ}(H:‖t‖≤1/2):ContinuousAt rr t:=by
  unfold rr;fun_prop (disch:=exact pow_ne_zero _ (denominator_nonzero H))
lemma rr_read {t:ℂ}(H:‖t‖≤1/2):ff t-polyF t=t^7*rr t:=by
  rw [letter_remainder t (denominator_nonzero H)];unfold rr;ring
lemma power_small {t:ℂ}(H:‖t‖≤1/2){n:ℕ}(N:0<n):‖t^n‖≤1/2:=by
  rw [norm_pow]
  have J:‖t‖^n≤‖t‖^1:=pow_le_pow_of_le_one (norm_nonneg _) (by linarith) N
  simpa using J.trans (by simpa using H)
def rr2(t:ℂ):ℂ:= -3+6*t^2-2*t^4+t^6*rr (t^2)
def rr3(t:ℂ):ℂ:= -2-3*t^3+6*t^6-2*t^9+t^12*rr (t^3)
lemma rr2_read {t:ℂ}(H:‖t‖≤1/2):ff (t^2)-(3*t^4-2*t^6)=t^8*rr2 t:=by
  have Q:=rr_read (power_small H (n:=2) (by decide));unfold rr2
  unfold polyF at Q;linear_combination (norm:=ring_nf) Q
lemma rr3_read {t:ℂ}(H:‖t‖≤1/2):ff (t^3)-3*t^6=t^9*rr3 t:=by
  have Q:=rr_read (power_small H (n:=3) (by decide));unfold rr3
  unfold polyF at Q;linear_combination (norm:=ring_nf) Q
def errLow(p:ℂ×Tor 2):ℂ:=A p.2*rr p.1+p.1*B p.2*rr2 p.1/2+p.1^2*C3 p.2*rr3 p.1/3
lemma errLow_cont (p:ℂ×Tor 2)(H:‖p.1‖≤1/2):ContinuousAt errLow p:=by
  have A0:Continuous A:=adj_cont 1
  have B0:Continuous B:=adj_cont 2
  have C0:Continuous C3:=adj_cont 3
  have R1:ContinuousAt rr p.1:=rr_cont H
  have R2:ContinuousAt rr2 p.1:=by
    unfold rr2;have G:=rr_cont (power_small H (n:=2) (by decide))
    fun_prop (disch:=assumption)
  have R3:ContinuousAt rr3 p.1:=by
    unfold rr3;have G:=rr_cont (power_small H (n:=3) (by decide))
    fun_prop (disch:=assumption)
  unfold errLow
  fun_prop (disch:=assumption)
lemma compactBound (F:ℂ×Tor 2→ℂ)(H:∀p,‖p.1‖≤1/2→ContinuousAt F p):
    ∃ C:ℝ,0<C ∧ ∀t x,‖t‖≤1/2→‖F (t,x)‖≤C:=by
  let K:Set (ℂ×Tor 2):=Metric.closedBall 0 (1/2) ×ˢ Set.univ
  have Kc:IsCompact K:=(isCompact_closedBall _ _).prod isCompact_univ
  have Fc:ContinuousOn F K:=by
    intro p P;apply (H p _).continuousWithinAt
    simpa [K,Metric.mem_closedBall,dist_zero_right] using P
  obtain ⟨C,hC⟩:=Kc.exists_bound_of_continuousOn Fc
  refine ⟨max C 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun t x ht=>?_⟩
  apply (hC (t,x) _).trans (le_max_left _ _)
  simpa [K,Metric.mem_closedBall,dist_zero_right] using ht
def L(t:ℂ)(x:Tor 2):ℂ:=∑' n:ℕ,term t x n
lemma low_read {t:ℂ}(H:‖t‖≤1/2)(x:Tor 2):
    L t x-exponentJet (A x) (B x) (C3 x) t=t^7*errLow (t,x)+(∑'n:ℕ,term t x (n+4)):=by
  have S:Summable (term t x):=(full_summable H x).of_norm
  unfold L;rw [←S.sum_add_tsum_nat_add 4]
  simp [Finset.sum_range_succ,term,A,B,C3]
  rw [winding_jet]
  have Q1:=rr_read H
  have Q2:=rr2_read H
  have Q3:=rr3_read H
  unfold errLow;simp only
  unfold A B C3
  linear_combination (norm:=ring_nf) adj 1 x*Q1+adj 2 x/2*Q2+adj 3 x/3*Q3
theorem uniform_exponent_error:
    ∃ C:ℝ,0<C ∧ ∀t x,‖t‖≤1/2→‖L t x-exponentJet (A x) (B x) (C3 x) t‖≤C*‖t‖^7:=by
  obtain ⟨C,Cpos,B⟩:=compactBound errLow errLow_cont
  refine ⟨C+400,by positivity,fun t x H=>?_⟩
  rw [low_read H x]
  have J:‖t‖^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ (norm_nonneg _) H _
  have D:0<1-‖t‖^2:=by linarith
  have T:200*‖t‖^8/(1-‖t‖^2)≤400*‖t‖^7:=by
    apply (div_le_iff₀ D).mpr
    rw [pow_succ ‖t‖ 7]
    nlinarith [mul_nonneg (pow_nonneg (norm_nonneg t) 7) (show 0≤400*(1-‖t‖^2)-200*‖t‖ by linarith)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow]
  have G:=mul_le_mul_of_nonneg_left (B t x H) (pow_nonneg (norm_nonneg t) 7)
  linarith [ (high_tail H x).trans T]
theorem L_cont {t:ℂ}(H:‖t‖≤1/2):Continuous (L t):=by
  have R:‖t‖^2<1:=by linarith [pow_le_pow_left₀ (norm_nonneg t) H 2]
  have S:Summable (fun n:ℕ=>200*(‖t‖^2)^n):=(summable_geometric_of_lt_one (sq_nonneg _) R).mul_left _
  unfold L
  refine continuous_tsum (u:=fun n:ℕ=>200*(‖t‖^2)^n) (fun n=>?_) S (fun n x=>?_)
  · unfold term;exact ((adj_cont (N:=2) (n:ℤ)).const_mul _).div_const _
  · rw [←pow_mul]
    by_cases h:n=0
    · simp [h,term]
    · exact winding_norm H x (Nat.pos_of_ne_zero h)
#print axioms uniform_exponent_error
#print axioms L_cont
end AdS5CFT4.SUSY.IndexSmall
