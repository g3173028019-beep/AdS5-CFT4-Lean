import AdS5CFT4.Moduli.LLMBargmannProbeCovariance
/-! Every bounded real probe in any injective finite occupied
Bargmann sea. Exchange suppression is positive from the genuine
Hermitian insertion Gram, giving a finite-rank variance bound. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ bare bare_integrable bare_overlap)
open MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate
def rawGram{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℝ)(a b:Fin N):ℂ:=
 ∫z,(f z:ℂ)*bare (u a) (u b) z ∂μ
lemma normalized_raw{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℝ)(a b:Fin N):
 gram u (realTest f) a b=rawGram u f a b/(u a).factorial:=by
 unfold gram realTest pair rawGram
 rw [←integral_div]
 apply integral_congr_ae
 filter_upwards with z
 ring
lemma raw_adjoint{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℝ)(a b:Fin N):
 rawGram u f b a=conj (rawGram u f a b):=by
 unfold rawGram
 rw [←integral_conj]
 apply integral_congr_ae
 filter_upwards with z
 simp only [bare,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
 ring
lemma exchange_positive_entry{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℝ)(a b:Fin N):
 (gram u (realTest f) a b*gram u (realTest f) b a).re≥0:=by
 rw [normalized_raw,normalized_raw,raw_adjoint u f a b,div_mul_div_comm,Complex.mul_conj']
 have E:((u a).factorial:ℂ)*(u b).factorial=((u a).factorial*(u b).factorial:ℝ):=by push_cast;ring
 rw [E,←Complex.ofReal_pow,←Complex.ofReal_div,Complex.ofReal_re]
 positivity
theorem exchange_nonnegative{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℝ):
 0≤(exchange u (realTest f) (realTest f)).re:=by
 unfold exchange
 simp only [Complex.re_sum]
 exact sum_nonneg (fun a _=>sum_nonneg (fun b _=>exchange_positive_entry u f a b))
lemma pair_diag{N:ℕ}(u:Fin N→ℕ)(a:Fin N)(z:ℂ):
 pair u a a z=orbital (u a) z z:=by unfold pair bare orbital;ring
lemma pair_diag_nonnegative{N:ℕ}(u:Fin N→ℕ)(a:Fin N)(z:ℂ):
 0≤(pair u a a z).re:=by
 rw [pair_diag,diagonal_moment,Complex.ofReal_re]
 positivity
lemma pair_diag_trace{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)(a:Fin N):
 (∫z,(pair u a a z).re ∂μ)=1:=by
 have E:=integral_re (pair_int u a a)
 change (∫z,(pair u a a z).re ∂μ)=(∫z,pair u a a z ∂μ).re at E
 rw [E,pair_unit hu]
 simp
theorem bounded_diag_second{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)(f:ℂ→ℝ)
 (hf:Continuous f){C:ℝ}(C0:0≤C)(B:∀z,|f z|≤C)(a:Fin N):
 (gram u (prodTest (realTest f) (realTest f)) a a).re≤C^2:=by
 have J:=realTest_product_good u f hf C0 B a a
 unfold gram
 have E:=integral_re J
 change (∫z,(prodTest (realTest f) (realTest f) z*pair u a a z).re ∂μ)=(∫z,prodTest (realTest f) (realTest f) z*pair u a a z ∂μ).re at E
 rw [←E]
 have R:Integrable (fun z=>C^2*(pair u a a z).re) μ:=(pair_int u a a).re.const_mul _
 calc
  _≤(∫z,C^2*(pair u a a z).re ∂μ):=by
   apply integral_mono J.re R
   intro z
   have E:f z^2≤C^2:=by
    rw [←sq_abs (f z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (B z) 2
   change ((f z:ℂ)*(f z:ℂ)*pair u a a z).re≤_
   rw [←Complex.ofReal_mul,Complex.mul_re]
   simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
   simpa [pow_two] using mul_le_mul_of_nonneg_right E (pair_diag_nonnegative u a z)
  _=C^2:=by rw [integral_const_mul,pair_diag_trace hu,mul_one]
theorem bounded_trace_second{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)(f:ℂ→ℝ)
 (hf:Continuous f){C:ℝ}(C0:0≤C)(B:∀z,|f z|≤C):
 (traceProbe u (prodTest (realTest f) (realTest f))).re≤(N:ℝ)*C^2:=by
 unfold traceProbe
 rw [Complex.re_sum]
 calc
  _≤∑a:Fin N,C^2:=sum_le_sum (fun a _=>bounded_diag_second hu f hf C0 B a)
  _=_:=by simp [nsmul_eq_mul]
theorem actual_variance_bound{n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u)(f:ℂ→ℝ)
 (hf:Continuous f){C:ℝ}(C0:0≤C)(B:∀z,|f z|≤C):
 (connected u (realTest f) (realTest f)).re≤(n+2:ℕ)*C^2:=by
 rw [actual_connected hu (realTest_good u f hf B) (realTest_good u f hf B)
     (realTest_product_good u f hf C0 B),Complex.sub_re]
 have A:=bounded_trace_second hu f hf C0 B
 have E:=exchange_nonnegative u f
 linarith
#print axioms exchange_nonnegative
#print axioms bounded_diag_second
#print axioms actual_variance_bound
end AdS5CFT4.Moduli.LLM.Probe
