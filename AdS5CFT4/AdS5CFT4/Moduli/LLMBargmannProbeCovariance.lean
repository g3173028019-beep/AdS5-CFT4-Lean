import AdS5CFT4.Moduli.LLMBargmannProbeObserve
/-! The original complex Slater connected expectation of two linear
probe statistics. The exchange term is an actual finite matrix of
measured one-body insertions, rather than a phenomenological
independent sampling model. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ bare bare_overlap)
open MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate
def prodTest(f g:ℂ→ℂ)(z:ℂ):ℂ:=f z*g z
lemma actual_stat_product{n:ℕ}(f g:ℂ→ℂ)(x:Fin (n+2)→ℂ):
 stat f x*stat g x=stat (prodTest f g) x+statDistinct f g x:=by
 unfold stat statDistinct prodTest
 rw [sum_mul]
 have E(j:Fin (n+2)):f (x j)*(∑k:Fin (n+2),g (x k))=
    f (x j)*g (x j)+∑l:Fin (n+1),f (x j)*g (x (j.succAbove l)):=by
  rw [Fin.sum_univ_succAbove _ j,mul_add,mul_sum]
 simp_rw [E,sum_add_distrib]
theorem actual_product_int{n:ℕ}{u:Fin (n+2)→ℕ}{f g:ℂ→ℂ}
 (hf:admissible u f)(hg:admissible u g)(hfg:admissible u (prodTest f g)):
 Integrable (fun x=>weight u x*(stat f x*stat g x)) (ensemble (Fin (n+2))):=by
 simp_rw [actual_stat_product,mul_add]
 exact (actual_stat_int hfg).add (actual_distinct_int hf hg)
def connected{N:ℕ}(u:Fin N→ℕ)(f g:ℂ→ℂ):ℂ:=
 expect u (fun x=>stat f x*stat g x)-expect u (stat f)*expect u (stat g)
def exchange{N:ℕ}(u:Fin N→ℕ)(f g:ℂ→ℂ):ℂ:=∑a,∑b,gram u f a b*gram u g b a
theorem actual_product_expect{n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u){f g:ℂ→ℂ}
 (hf:admissible u f)(hg:admissible u g)(hfg:admissible u (prodTest f g)):
 expect u (fun x=>stat f x*stat g x)=
 traceProbe u (prodTest f g)+traceProbe u f*traceProbe u g-exchange u f g:=by
 unfold expect
 simp_rw [actual_stat_product,mul_add]
 rw [integral_add (actual_stat_int hfg) (actual_distinct_int hf hg),add_div]
 change expect u (stat (prodTest f g))+expect u (statDistinct f g)=_
 rw [actual_stat hu hfg,actual_distinct_stat hu hf hg]
 unfold directExchange traceProbe exchange
 simp_rw [sum_sub_distrib]
 -- The two independent color sums in the direct term factor exactly.
 have E:(∑a:Fin (n+2),∑b:Fin (n+2),gram u f a a*gram u g b b)=
   (∑a:Fin (n+2),gram u f a a)*(∑b:Fin (n+2),gram u g b b):=by
  simp_rw [←mul_sum]
  rw [←sum_mul]
 simp_rw [E]
 ring
theorem actual_connected{n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u){f g:ℂ→ℂ}
 (hf:admissible u f)(hg:admissible u g)(hfg:admissible u (prodTest f g)):
 connected u f g=traceProbe u (prodTest f g)-exchange u f g:=by
 unfold connected
 rw [actual_product_expect hu hf hg hfg,actual_stat hu hf,actual_stat hu hg]
 ring
lemma bounded_admissible{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℂ)(hf:Continuous f){C:ℝ}(B:∀z,‖f z‖≤C):
 admissible u f:=fun a b=>(pair_int u a b).bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall B)
def realTest(f:ℂ→ℝ)(z:ℂ):ℂ:=(f z:ℂ)
lemma realTest_good{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℝ)(hf:Continuous f){C:ℝ}(B:∀z,|f z|≤C):
 admissible u (realTest f):=by
 apply bounded_admissible u _ (Complex.continuous_ofReal.comp hf)
 intro z
 simpa [realTest,Complex.norm_real,Real.norm_eq_abs] using B z
lemma realTest_product_good{N:ℕ}(u:Fin N→ℕ)(f:ℂ→ℝ)(hf:Continuous f){C:ℝ}(C0:0≤C)(B:∀z,|f z|≤C):
 admissible u (prodTest (realTest f) (realTest f)):=by
 apply bounded_admissible u _ ((Complex.continuous_ofReal.comp hf).mul (Complex.continuous_ofReal.comp hf)) (C:=C*C)
 intro z
 change ‖(f z:ℂ)*(f z:ℂ)‖≤C*C
 rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
 exact mul_le_mul (B z) (B z) (abs_nonneg _) C0
#print axioms actual_product_expect
#print axioms actual_connected
#print axioms realTest_product_good
end AdS5CFT4.Moduli.LLM.Probe
