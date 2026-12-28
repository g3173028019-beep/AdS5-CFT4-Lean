import AdS5CFT4.Localization.AdjointWilsonWeights
import AdS5CFT4.Localization.CanonicalD5Response
/-! # Positive measure of the actual finite rank adjoint character
Push forward the literal Hermitian Weyl-Gaussian along every
adjoint root weight, with N−1 zero weights, and retain them all
in a positive finite measure. The MGF exactly gives the original
matrix-model normalized character for all real sources, and the
original common center drops out before integration.
-/
open Real MeasureTheory ProbabilityTheory Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.AdjointWilsonMeasure
open AdjointWilsonWeights MassLinear
variable (N:ℕ) [NeZero N]

def marked(p:Fin N×Fin N):Measure ℝ:=(weylMeasure N).map (weight N p)
def adjMeasure:Measure ℝ:=∑p∈weights N,marked N p
def wilson(t:ℝ):ℝ:=(∫x:cartan N,character N t x ∂weylMeasure N)/((N:ℝ)^2-1)/partition N

theorem root_meas(p:Fin N×Fin N):Measurable (weight N p):=by unfold weight;fun_prop
theorem exp_i(p:Fin N×Fin N)(t:ℝ):
    Integrable (fun z:ℝ ↦exp (t*z)) (marked N p):=by
  rw [marked,integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop) (root_meas N p).aemeasurable]
  refine (finite_exp (fun i ↦t*source N p i)).congr (Filter.Eventually.of_forall (fun x ↦?_))
  change exp (lin (fun i ↦t*source N p i) x)=exp (t*weight N p x)
  rw [show lin (fun i ↦t*source N p i) x=t*lin (source N p) x by
    unfold lin;rw [mul_sum];apply sum_congr rfl;intro i _;ring,root_lin]

theorem exp_all:integrableExpSet (fun z:ℝ ↦z) (adjMeasure N)=univ:=by
  ext t
  simp only [integrableExpSet,Set.mem_ofPred_eq,Set.mem_univ,iff_true,adjMeasure,integrable_finsetSum_measure]
  intro p _
  exact exp_i N p t

theorem power_i(p:Fin N×Fin N)(m:ℕ):
    Integrable (fun z:ℝ ↦z^m) (marked N p):=by
  rw [marked,integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop) (root_meas N p).aemeasurable]
  simpa only [Function.comp_def,←root_lin] using power (source N p) m

theorem power_int(p:Fin N×Fin N)(m:ℕ):
    (∫z:ℝ,z^m ∂marked N p)=∫x:cartan N,weight N p x^m ∂weylMeasure N:=by
  rw [marked,integral_map (root_meas N p).aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]

theorem marked_exp(p:Fin N×Fin N)(t:ℝ):
    (∫z:ℝ,exp (t*z) ∂marked N p)=∫x:cartan N,exp (t*weight N p x) ∂weylMeasure N:=by
  rw [marked,integral_map (root_meas N p).aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]

theorem character_i(t:ℝ):Integrable (character N t) (weylMeasure N):=by
  unfold character
  apply integrable_finsetSum
  intro p _
  exact (integrable_map_measure (μ:=weylMeasure N) (f:=weight N p)
    (g:=fun z:ℝ ↦exp (t*z)) (by apply Continuous.aestronglyMeasurable;fun_prop) (root_meas N p).aemeasurable).1 (exp_i N p t)

theorem mgf_integral(t:ℝ):
    mgf (fun z:ℝ ↦z) (adjMeasure N) t=∫x:cartan N,character N t x ∂weylMeasure N:=by
  unfold mgf adjMeasure
  rw [integral_finsetSum_measure (fun p _ ↦exp_i N p t)]
  simp_rw [marked_exp]
  unfold character
  rw [integral_finsetSum]
  intro p _
  exact (integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop) (root_meas N p).aemeasurable).1 (exp_i N p t)

theorem measured_mgf (N0:2≤N)(t:ℝ):
    mgf (fun z:ℝ ↦z) (adjMeasure N) t=wilson N t*(((N:ℝ)^2-1)*partition N):=by
  rw [mgf_integral]
  unfold wilson
  have D:0<(N:ℝ)^2-1:=by
    have H:(2:ℝ)≤N:=by exact_mod_cast N0
    nlinarith [sq_nonneg ((N:ℝ)-2)]
  field_simp [D.ne',(partition_pos N).ne']

def moment(m:ℕ):ℝ:=∫z:ℝ,z^m ∂adjMeasure N
theorem moment_eq(m:ℕ):
    moment N m=∫x:cartan N,∑p∈weights N,weight N p x^m ∂weylMeasure N:=by
  unfold moment adjMeasure
  rw [integral_finsetSum_measure (fun p _ ↦power_i N p m)]
  simp_rw [power_int]
  rw [integral_finsetSum]
  intro p _
  simpa only [←root_lin] using power (source N p) m

theorem mgf_zero:
    mgf (fun z:ℝ ↦z) (adjMeasure N) 0=(((N:ℝ)^2-1)*partition N):=by
  rw [mgf_integral]
  simp only [character,zero_mul,exp_zero,sum_const,nsmul_eq_mul,mul_one,card_weights,integral_const]
  have N0:0<N:=Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Nat.cast_sub (by have :=pow_pos N0 2;omega :1≤N^2)]
  push_cast
  rw [←measure_one N,integral_const,smul_eq_mul]
  ring

#print axioms measured_mgf
#print axioms moment_eq
end AdS5CFT4.Localization.AdjointWilsonMeasure
