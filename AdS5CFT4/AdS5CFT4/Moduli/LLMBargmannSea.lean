import AdS5CFT4.Moduli.LLMQuantumEdge
import AdS4CFT3.D4FluxActualBargmannProbabilityMeasure

/-! The exact finite-rank analytic Bargmann projector underlying the
Husimi symbol. Composition, measured trace and normalized coherent-state
diagonal are evaluated from its genuine complex Gaussian orbital Gram. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ bare bare_overlap bare_integrable)
open Real Set MeasureTheory Finset
open scoped ComplexConjugate BigOperators Topology
def orbital(k:ℕ)(z w:ℂ):ℂ:=(z^k*conj (w^k))/(k.factorial:ℂ)
def projector(S:Finset ℕ)(z w:ℂ):ℂ:=∑k∈S,orbital k z w
def coherentFill(S:Finset ℕ)(z:ℂ):ℝ:=exp (-(‖z‖^2))*(projector S z z).re
def pref(i j:ℕ)(z w:ℂ):ℂ:=z^i*conj (w^j)/((i.factorial:ℂ)*j.factorial)
theorem pairing_factor (i j:ℕ)(z w a:ℂ):
    orbital i z a*orbital j a w=pref i j z w*bare i j a:=by unfold orbital pref bare;ring
theorem pairing_int(i j:ℕ)(z w:ℂ):Integrable (fun a↦orbital i z a*orbital j a w) μ:=by
  simp_rw [pairing_factor];exact (bare_integrable i j).const_mul _
theorem pairing_value(i j:ℕ)(z w:ℂ):
    (∫a,orbital i z a*orbital j a w ∂μ)=if i=j then orbital i z w else 0:=by
  simp_rw [pairing_factor];rw [integral_const_mul,bare_overlap]
  by_cases h:i=j
  · subst j;simp only [ite_true];unfold pref orbital;field_simp
  · simp [h]
theorem projector_composition(S T:Finset ℕ)(z w:ℂ):
    (∫a,projector S z a*projector T a w ∂μ)=projector (S∩T) z w:=by
  classical
  simp only [projector,sum_mul,mul_sum]
  rw [integral_finsetSum T (fun j _↦integrable_finsetSum S (fun i _↦pairing_int i j z w))]
  simp_rw [integral_finsetSum S (fun i _↦pairing_int i _ z w),pairing_value]
  simp only [sum_ite_eq']
  rw [←sum_filter];congr 1;ext k;simp [and_comm]
theorem diagonal_moment (k:ℕ)(z:ℂ):orbital k z z=((‖z‖^2)^k/k.factorial:ℝ):=by
  unfold orbital;rw [Complex.mul_conj',norm_pow]
  push_cast;ring
theorem diagonal_factor(k:ℕ)(z:ℂ):orbital k z z=(k.factorial:ℂ)⁻¹*bare k k z:=by unfold orbital bare;ring
theorem trace_projector(S:Finset ℕ):
    (∫z,projector S z z ∂μ)=(S.card:ℂ):=by
  simp_rw [projector,diagonal_factor]
  rw [integral_finsetSum _ (fun i _↦(bare_integrable i i).const_mul _)]
  simp [integral_const_mul,bare_overlap,Nat.factorial_ne_zero]
theorem coherent_trace (S:Finset ℕ)(z:ℂ):coherentFill S z=∑k∈S,weight (‖z‖^2) k:=by
  unfold coherentFill projector
  simp only [diagonal_moment,Complex.re_sum,Complex.ofReal_re,weight,mul_sum,mul_div_assoc]
theorem ground_symbol(N:ℕ)(z:ℂ):coherentFill (range N) z=seaProfile N (‖z‖^2):=coherent_trace _ _
theorem quantum_to_disk {a:ℝ}(ha:0<a)(off:a≠1)(p:ℕ→ℂ)(rad:∀N,‖p N‖^2=a*N):
    Filter.Tendsto (fun N↦coherentFill (range N) (p N)) Filter.atTop (𝓝 (if a<1 then 1 else 0)):=by
  simp_rw [ground_symbol,rad];exact sharp_disk_limit ha off
#print axioms projector_composition
#print axioms trace_projector
#print axioms quantum_to_disk
end AdS5CFT4.Moduli.LLM
