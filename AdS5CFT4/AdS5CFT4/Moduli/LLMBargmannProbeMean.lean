import AdS5CFT4.Moduli.LLMBargmannProbeBound
/-! The mean of an actual sampled Bargmann Slater linear statistic
is exactly the measured coherent symbol, in honest planar Haar
measure rather than an independent point sampling assumption. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Ginibre
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure
 (μ density density_measurable density_coe)
open MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate NNReal ENNReal
def occupiedSet{N:ℕ}(u:Fin N→ℕ):Finset ℕ:=univ.image u
lemma point_projector{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)(z:ℂ):
 (∑a:Fin N,pair u a a z)=projector (occupiedSet u) z z:=by
 simp_rw [pair_diag]
 unfold projector occupiedSet
 rw [sum_image hu.injOn]
lemma trace_insert_integrable{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)
 {f:ℂ→ℂ}(hf:admissible u f):
 Integrable (fun z=>f z*projector (occupiedSet u) z z) μ:=by
 simp_rw [←point_projector hu,mul_sum]
 exact integrable_finsetSum _ (fun a _=>hf a a)
lemma trace_insert_read{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)
 {f:ℂ→ℂ}(hf:admissible u f):
 traceProbe u f=∫z,f z*projector (occupiedSet u) z z ∂μ:=by
 unfold traceProbe gram
 simp_rw [←point_projector hu,mul_sum]
 rw [integral_finsetSum _ (fun a _=>hf a a)]
theorem actual_trace_Husimi{N:ℕ}{u:Fin N→ℕ}(hu:Function.Injective u)
 (f:ℂ→ℝ)(hf:admissible u (realTest f)):
 (traceProbe u (realTest f)).re=(∫z:ℂ,f z*coherentFill (occupiedSet u) z)/Real.pi:=by
 rw [trace_insert_read hu hf]
 have I:=trace_insert_integrable hu hf
 have E:=integral_re I
 change (∫z,(realTest f z*projector (occupiedSet u) z z).re ∂μ)=
   (∫z,realTest f z*projector (occupiedSet u) z z ∂μ).re at E
 rw [←E]
 have P(z:ℂ):(realTest f z*projector (occupiedSet u) z z).re=
   f z*(projector (occupiedSet u) z z).re:=by
  simp [realTest,Complex.mul_re]
 simp_rw [P]
 rw [μ,integral_withDensity_eq_integral_smul density_measurable]
 have D(z:ℂ):density z • (f z*(projector (occupiedSet u) z z).re)=
     Real.pi⁻¹*(f z*coherentFill (occupiedSet u) z):=by
  rw [NNReal.smul_def,smul_eq_mul,density_coe,coherentFill]
  ring
 simp_rw [D]
 rw [integral_const_mul]
 ring
theorem actual_expect_Husimi{n:ℕ}{u:Fin (n+1)→ℕ}(hu:Function.Injective u)
 (f:ℂ→ℝ)(hf:admissible u (realTest f)):
 (expect u (stat (realTest f))).re=(∫z:ℂ,f z*coherentFill (occupiedSet u) z)/Real.pi:=by
 rw [actual_stat hu hf,actual_trace_Husimi hu f hf]
#print axioms actual_trace_Husimi
#print axioms actual_expect_Husimi
end AdS5CFT4.Moduli.LLM.Probe
