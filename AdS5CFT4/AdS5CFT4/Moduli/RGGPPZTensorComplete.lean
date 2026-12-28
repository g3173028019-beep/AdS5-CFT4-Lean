import AdS5CFT4.Moduli.RGGPPZTensorInnerProduct
import Mathlib.Topology.ContinuousMap.Weierstrass
/-! Exhaustiveness of the discrete eigenvalues for the regular
envelope class: F is C² through both endpoints after extracting
the source-free factor (1-v)² from the tensor amplitude.
This is NOT a classification of arbitrarily singular self-adjoint
extensions of the five-dimensional IR endpoint. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
open Real Set MeasureTheory Polynomial Finset
open scoped Interval BigOperators
def pairing(F:ℝ→ℝ)(Q:Polynomial ℝ):ℝ:=∫v in (0:ℝ)..1,weight v*F v*Q.eval v
private theorem pair_int {F:ℝ→ℝ}(h:ContinuousOn F (Icc 0 1))(Q:Polynomial ℝ):
    IntervalIntegrable (fun v=>weight v*F v*Q.eval v) volume 0 1:=by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (((show Continuous weight by unfold weight;fun_prop).continuousOn.mul h).mul (show Continuous (fun v=>Q.eval v) by fun_prop).continuousOn)
theorem pair_add {F:ℝ→ℝ}(h:ContinuousOn F (Icc 0 1))(P Q:Polynomial ℝ):
    pairing F (P+Q)=pairing F P+pairing F Q:=by
  unfold pairing;simp_rw [eval_add,mul_add];rw [intervalIntegral.integral_add (pair_int h P) (pair_int h Q)]
theorem pair_scale(F:ℝ→ℝ)(a:ℝ)(Q:Polynomial ℝ):pairing F (Polynomial.C a*Q)=a*pairing F Q:=by
  have e(v:ℝ):weight v*F v*(Polynomial.C a*Q).eval v=a*(weight v*F v*Q.eval v):=by simp;ring
  unfold pairing;simp_rw [e,intervalIntegral.integral_const_mul]
theorem pair_sum {F:ℝ→ℝ}(h:ContinuousOn F (Icc 0 1)){X:Type*}(s:Finset X)(Q:X→Polynomial ℝ):
    pairing F (∑i∈s,Q i)=∑i∈s,pairing F (Q i):=by
  classical
  induction s using Finset.induction_on with
  |empty=>simp [pairing]
  |insert a s e ih=>rw [sum_insert e,pair_add h,ih,sum_insert e]
theorem all_polynomial_tests {F:ℝ→ℝ}(h:ContinuousOn F (Icc 0 1))
    (orth:∀n,pairing F (p n)=0):∀Q:Polynomial ℝ,pairing F Q=0:=by
  have mono:∀k:ℕ,pairing F (X^k)=0:=by
    intro k
    induction k using Nat.strong_induction_on with
    |ind k ih=>
      have e:=orth k
      unfold p at e
      rw [sum_range_succ,pair_add h,pair_sum h,pair_scale] at e
      have z:(∑x∈range k,pairing F (Polynomial.C (c k x)*X^x))=0:=by
        apply Finset.sum_eq_zero;intro x hx
        rw [pair_scale,ih x (mem_range.mp hx),mul_zero]
      rw [z,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (c_nonzero (by rfl))
  intro Q
  induction Q using Polynomial.induction_on' with
  |add P Q hP hQ=>rw [pair_add h,hP,hQ,add_zero]
  |monomial k a=>rw [←C_mul_X_pow_eq_monomial,pair_scale,mono,mul_zero]
theorem weighted_complete {F:ℝ→ℝ}(h:ContinuousOn F (Icc 0 1))
    (orth:∀n,pairing F (p n)=0):∀x∈Ioo (0:ℝ) 1,F x=0:=by
  intro x hx
  by_contra e
  have wc:ContinuousOn weight (Icc 0 1):=(show Continuous weight by unfold weight;fun_prop).continuousOn
  let I:=∫v in (0:ℝ)..1,weight v*F v^2
  have hf:ContinuousOn (fun v=>weight v*F v^2) (Icc 0 1):=wc.mul (h.pow 2)
  have ip:0<I:=by
    apply intervalIntegral.integral_pos zero_lt_one hf
    · intro v hv;unfold weight;positivity [hv.1]
    · exact ⟨x,Ioo_subset_Icc_self hx,by unfold weight;positivity [hx.1,hx.2,sq_pos_of_ne_zero e]⟩
  obtain ⟨M,m⟩:=isCompact_Icc.bddAbove_image ((wc.mul h).abs)
  have bd(v:ℝ)(hv:v∈Icc (0:ℝ) 1):|weight v*F v|≤M:=m ⟨v,hv,rfl⟩
  have Mp:0≤M:=(abs_nonneg _).trans (bd 0 (by norm_num))
  let ε:=I/(2*(M+1))
  have ep:0<ε:=by unfold ε;positivity
  obtain ⟨Q,Qb⟩:=exists_polynomial_near_of_continuousOn 0 1 F h ε ep
  have qc:ContinuousOn (fun v=>weight v*F v*Q.eval v) (Icc 0 1):=(wc.mul h).mul (show Continuous (fun v=>Q.eval v) by fun_prop).continuousOn
  have J:(∫v in (0:ℝ)..1,weight v*F v*(F v-Q.eval v))=I:=by
    have ex(v:ℝ):weight v*F v*(F v-Q.eval v)=weight v*F v^2-weight v*F v*Q.eval v:=by ring
    simp_rw [ex,intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc zero_le_one) (qc.intervalIntegrable_of_Icc zero_le_one)]
    change I-pairing F Q=I
    rw [all_polynomial_tests h orth Q,sub_zero]
  have mon: (∫v in (0:ℝ)..1,weight v*F v*(F v-Q.eval v)) ≤ ∫_ in (0:ℝ)..1,M*ε:=by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((wc.mul h |>.mul (h.sub (show Continuous (fun v=>Q.eval v) by fun_prop).continuousOn)).intervalIntegrable_of_Icc zero_le_one)
      (intervalIntegrable_const)
    intro v hv
    have q:|F v-Q.eval v|≤ε:=by rw [abs_sub_comm];exact (Qb v hv).le
    have b:=mul_le_mul (bd v hv) q (abs_nonneg _) Mp
    rw [←abs_mul] at b
    exact (le_abs_self _).trans b
  rw [J,intervalIntegral.integral_const] at mon
  simp at mon
  have sz:M*ε<I:=by
    unfold ε
    have e:0<2*(M+1):=by positivity
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ e).mpr
    nlinarith only [mul_pos ip (show 0<M+2 by linarith)]
  linarith
/-- A general regular C² envelope satisfying the same measured
Sturm–Liouville operator and not identically zero must have one of
the polynomial eigenvalues. No extra singular extension assumed. -/
theorem regular_eigenvalue {F F1 F2:ℝ→ℝ}{Λ:ℝ}
    (h:∀v∈Icc (0:ℝ) 1,HasDerivAt F (F1 v) v)
    (h1:∀v∈Icc (0:ℝ) 1,HasDerivAt F1 (F2 v) v)
    (ode:∀v∈Icc (0:ℝ) 1,v*(1-v)*F2 v+(2-5*v)*F1 v+Λ*F v=0)
    (nonzero:∃x∈Ioo (0:ℝ) 1,F x≠0):
    ∃n:ℕ,Λ=lam n:=by
  by_contra e
  have hc:ContinuousOn F (Icc 0 1):=fun v hv=>(h v hv).continuousAt.continuousWithinAt
  have hc1:ContinuousOn F1 (Icc 0 1):=fun v hv=>(h1 v hv).continuousAt.continuousWithinAt
  have fluxF(v:ℝ)(hv:v∈Icc (0:ℝ) 1):
      HasDerivAt (fun x=>jweight x*F1 x) (-Λ*weight v*F v) v:=by
    apply ((((hasDerivAt_id v).pow 2).fun_mul (((hasDerivAt_id v).const_sub 1).pow 3)).fun_mul (h1 v hv)).congr_deriv
    unfold weight;simp only [id_eq,Pi.pow_apply];linear_combination v*(1-v)^2*ode v hv
  have tests(n:ℕ):pairing F (p n)=0:=by
    let W:=fun v=>jweight v*F1 v*(p n).eval v-F v*flux n v
    have d(v:ℝ)(hv:v∈Icc (0:ℝ) 1):
        HasDerivAt W ((lam n-Λ)*(weight v*F v*(p n).eval v)) v:=by
      apply (((fluxF v hv).fun_mul ((p n).hasDerivAt v)).fun_sub (((h v hv).fun_mul (flux_jet n v)))).congr_deriv
      unfold flux;ring
    have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv=>d v (by simpa [Set.uIcc_of_le zero_le_one] using hv))
      ((pair_int hc (p n)).const_mul (lam n-Λ))
    rw [intervalIntegral.integral_const_mul] at I
    simp [W,flux,jweight] at I
    have nz:lam n-Λ≠0:=by intro en;apply e;exact ⟨n,(sub_eq_zero.mp en).symm⟩
    exact I.resolve_left nz
  obtain ⟨x,hx,hn⟩:=nonzero
  exact hn (weighted_complete hc tests x hx)
#print axioms all_polynomial_tests
#print axioms regular_eigenvalue
end AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
