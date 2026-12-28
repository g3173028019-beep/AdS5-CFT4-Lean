import AdS5CFT4.Localization.DefectBootstrapOPEEnvelope
import AdS5CFT4.Localization.DefectBootstrapSpectral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! From the actual convergent positive OPE at the physical crossing
midpoint and a fixed gap d>1, prove both integrated-kernel spectral
summabilities and actual integral/sum exchange. This is not uniform at
the moving weak-coupling threshold; use the distinct threshold proof
there. The CFT midpoint OPE itself is the physical input. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace AdS5CFT4.Localization.DefectBootstrap

def cap1(d:ℝ):ℝ:=8/((d-1)*d)
def cap2(d:ℝ):ℝ:=2/(d*(d+1))

lemma cap1_order{d Δ:ℝ}(D:1<d)(E:d≤Δ):cap1 Δ ≤ cap1 d:=by
  unfold cap1
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  gcongr <;> linarith
lemma cap2_order{d Δ:ℝ}(D:1<d)(E:d≤Δ):cap2 Δ ≤ cap2 d:=by
  unfold cap2
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  gcongr <;> linarith

theorem midpoint_summability(δ a:ℕ→ℝ)(A:∀i,0≤a i){d:ℝ}(D:1<d)(G:∀i,d≤δ i)
    (S:Summable (fun i=>a i*mid (δ i))):
    Summable (fun i=>a i*(-I1 (δ i))) ∧ Summable (fun i=>a i*I2 (δ i)):=by
  have P(i:ℕ):1<δ i:=D.trans_le (G i)
  constructor
  · apply (S.mul_left (cap1 d)).of_nonneg_of_le
    · intro i
      exact mul_nonneg (A i) (neg_nonneg.mpr (I1_negative (P i)).le)
    · intro i
      have H: -I1 (δ i) ≤ cap1 d*mid (δ i):=
        (midpoint_I1_bound (P i)).trans
        (mul_le_mul_of_nonneg_right (cap1_order D (G i)) (mid_pos (P i)).le)
      exact (mul_le_mul_of_nonneg_left H (A i)).trans_eq (by ring)
  · apply (S.mul_left (cap2 d)).of_nonneg_of_le
    · intro i
      exact mul_nonneg (A i) (I2_positive (P i)).le
    · intro i
      have H:I2 (δ i) ≤ cap2 d*mid (δ i):=
        (midpoint_I2_bound (P i)).trans
        (mul_le_mul_of_nonneg_right (cap2_order D (G i)) (mid_pos (P i)).le)
      exact (mul_le_mul_of_nonneg_left H (A i)).trans_eq (by ring)

theorem norm_integral_K1{Δ c:ℝ}(D:1<Δ)(C:0≤c):
    (∫x,‖c*(-K1 Δ x)‖ ∂μ)=c*(-I1 Δ):=by
  have E:∀ᵐx ∂μ,‖c*(-K1 Δ x)‖=c*(-K1 Δ x):=by
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    have P:0≤ -K1 Δ x:=by
      rw [K1_weight X.1 (by linarith [X.2]),neg_mul,neg_neg]
      exact mul_nonneg (by linarith [weight_strict X.1 X.2]) (K2_pos D X.1 X.2).le
    exact Real.norm_of_nonneg (mul_nonneg C P)
  rw [integral_congr_ae E,integral_const_mul,integral_neg,I1]

theorem norm_integral_K2{Δ c:ℝ}(D:1<Δ)(C:0≤c):
    (∫x,‖c*K2 Δ x‖ ∂μ)=c*I2 Δ:=by
  have E:∀ᵐx ∂μ,‖c*K2 Δ x‖=c*K2 Δ x:=by
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    exact Real.norm_of_nonneg (mul_nonneg C (K2_pos D X.1 X.2).le)
  rw [integral_congr_ae E,integral_const_mul,I2]

theorem actual_OPE_exchange(δ a:ℕ→ℝ)(A:∀i,0≤a i){d:ℝ}(D:1<d)(G:∀i,d≤δ i)
    (S:Summable (fun i=>a i*mid (δ i))):
    (∫x,∑'i,a i*(-K1 (δ i) x) ∂μ)=spectral1 δ a ∧
    (∫x,∑'i,a i*K2 (δ i) x ∂μ)=spectral2 δ a:=by
  have P(i:ℕ):1<δ i:=D.trans_le (G i)
  have H:=midpoint_summability δ a A D G S
  constructor
  · have F:Summable (fun i=>∫x,‖a i*(-K1 (δ i) x)‖ ∂μ):=by
      have E(i:ℕ): (∫x,‖a i*(-K1 (δ i) x)‖ ∂μ)=a i*(-I1 (δ i)):=norm_integral_K1 (P i) (A i)
      simp_rw [E]
      exact H.1
    have T:=integral_tsum_of_summable_integral_norm
      (fun i:ℕ=>((K1_int (P i)).neg.const_mul (a i))) F
    symm
    unfold spectral1
    simp only [Pi.neg_apply] at T
    rw [←T]
    simp only [Pi.neg_apply,integral_const_mul,integral_neg,I1]
  · have F:Summable (fun i=>∫x,‖a i*K2 (δ i) x‖ ∂μ):=by
      have E(i:ℕ): (∫x,‖a i*K2 (δ i) x‖ ∂μ)=a i*I2 (δ i):=norm_integral_K2 (P i) (A i)
      simp_rw [E]
      exact H.2
    have T:=integral_tsum_of_summable_integral_norm (fun i:ℕ=>(K2_int (P i)).const_mul (a i)) F
    symm
    unfold spectral2
    rw [←T]
    simp only [integral_const_mul,I2]

#print axioms midpoint_summability
#print axioms actual_OPE_exchange
end AdS5CFT4.Localization.DefectBootstrap
