import AdS5CFT4.Moduli.LLMTraceGaussianIsometry
import AdS5CFT4.Moduli.LLMYoungTraceLift
/-! # All-Young finite-N Hilbert metric in the half-BPS sector
All matrix integrals use the N² independent entries of the free complex
adjoint; collision-safe radial transfer and a measured independent
N-particle determinant integral establish the exact answer. This is not
a claim to full interacting SYM or state-by-state classical geometries. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge Ginibre AdS5CFT4.Protected
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient (sea numerator)
open AdS5CFT4.Protected.TraceSplit (tr)
open scoped BigOperators ComplexConjugate
def contentNorm {N:ℕ}(m:GNO N):ℂ:=∏i:Fin N,(((m.val i+i.val).factorial:ℂ)/i.val.factorial)
theorem vac_metric(N:ℕ):Gaussian.inner (sea N) (sea N)=(metric (ground N):ℂ):=num_pair (ground N)
theorem vac_nz(N:ℕ):(metric (ground N):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (metric_pos _).ne'
theorem occupied_pair {N:ℕ}(u v:Occupation N):Gaussian.inner (numerator u.val) (numerator v.val)=(if u=v then (metric u:ℂ) else 0):=by
  unfold Gaussian.inner;simp only [eval_num];exact measured_orth u v
theorem weighted_gram {N:ℕ}(m n:GNO N):
    Gaussian.inner (field m) (field n)*(metric (ground N):ℂ)=
      if m=n then (metric (fill m):ℂ) else 0:=by
  classical
  obtain ⟨p,mp,ep⟩:=young_lift m;obtain ⟨q,mq,eq⟩:=young_lift n
  have z:=measured_isometry N p q
  rw [mp,mq,vac_metric,T,T,ep,eq,occupied_pair] at z
  have inj:Function.Injective (@fill N):=(states N).injective
  simpa only [inj.eq_iff] using z
theorem content_ratio {N:ℕ}(m:GNO N):
    (metric (fill m):ℂ)/(metric (ground N):ℂ)=contentNorm m:=by
  simp only [metric,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_natCast,contentNorm,fill,ground,prod_div_distrib]
  rw [mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero N)]
theorem all_young_gram {N:ℕ}(m n:GNO N):
    Gaussian.inner (field m) (field n)=if m=n then contentNorm m else 0:=by
  classical
  have z:=weighted_gram m n
  by_cases h:m=n
  · rw [if_pos h] at z ⊢;rw [←content_ratio];exact (eq_div_iff (vac_nz N)).mpr z
  · rw [if_neg h] at z ⊢;exact (mul_eq_zero.mp z).resolve_right (vac_nz N)

theorem trace_amplitude {N:ℕ}(m n:GNO N)(k:ℕ):
    Gaussian.inner (field n) (tr N k*field m)*(metric (ground N):ℂ)=hop (fill m) (fill n) k:=by
  obtain ⟨p,mp,ep⟩:=young_lift m;obtain ⟨q,mq,eq⟩:=young_lift n
  have z:=measured_isometry N q (p*X k)
  rw [map_mul,matrix_letter,mp,mq,mul_comm (field m),vac_metric,tletter,T,T,ep,eq,hop_polys] at z
  exact z
#print axioms all_young_gram
#print axioms trace_amplitude
end AdS5CFT4.Moduli.LLM.Radial
