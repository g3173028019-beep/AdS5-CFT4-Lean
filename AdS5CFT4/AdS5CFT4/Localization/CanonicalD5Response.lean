import AdS5CFT4.Localization.ExteriorWilson
import AdS5CFT4.Localization.MassLinear
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
/-! # Convexity and actual derivative of the finite-rank exterior-loop source
The sum over k-subsets in the true Gaussian-Weyl exterior character
is exactly the Laplace transform of a finite sum of pushforward
measures, one for each original subset. This is not an assumed
continuum eigenvalue density. Every real source has a finite moment.
Thus the exact log-character is an analytic cumulant-generating
function up to a constant; its actual second derivative is a
nonnegative measured tilted variance. No passage of derivatives
through a strong-coupling limit is asserted without secant bounds.
-/
open Real MeasureTheory ProbabilityTheory Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CanonicalD5Response
open ExteriorWilson MassLinear
def sourceVec {N:ℕ}(s:Finset (Fin N)):cartan N:=charges s (1/(2*sqrt N))
def markedMeasure {N:ℕ}(s:Finset (Fin N)):Measure ℝ:=
  (weylMeasure N).map (lin (sourceVec s))
def characterMeasure(N k:ℕ):Measure ℝ:=
  ∑s∈(univ:Finset (Fin N)).powersetCard k,markedMeasure s
theorem source_meas {N:ℕ}(s:Finset (Fin N)):Measurable (lin (sourceVec s)):=by
  unfold lin;fun_prop
theorem scaled_lin {N:ℕ}(s:Finset (Fin N))(b:ℝ)(x:cartan N):
    b*lin (sourceVec s) x=lin (fun i ↦b*sourceVec s i) x:=by unfold lin;rw [Finset.mul_sum];apply sum_congr rfl;intro i _;ring
theorem marked_exp_i {N:ℕ}(s:Finset (Fin N))(b:ℝ):
    Integrable (fun y:ℝ ↦exp (b*y)) (markedMeasure s):=by
  unfold markedMeasure
  rw [integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop) (source_meas s).aemeasurable]
  refine (finite_exp (fun i ↦b*sourceVec s i)).congr (Filter.Eventually.of_forall (fun x ↦?_))
  simp only [Function.comp_apply,scaled_lin]
theorem exp_all(N k:ℕ):integrableExpSet (fun y:ℝ ↦y) (characterMeasure N k)=univ:=by
  ext b
  simp only [integrableExpSet,Set.mem_ofPred_eq,Set.mem_univ,iff_true,characterMeasure,integrable_finsetSum_measure]
  intro s _
  exact marked_exp_i s b
theorem marked_exp {N:ℕ}(s:Finset (Fin N))(b:ℝ):
    (∫y:ℝ,exp (b*y) ∂markedMeasure s)=sourceIntegral (charges s (b/(2*sqrt N))) :=by
  rw [markedMeasure,integral_map (source_meas s).aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
  change mgf (lin (sourceVec s)) (weylMeasure N) b=_
  rw [mgf_eq]
  congr 1
  ext i
  by_cases H:i∈s <;> simp [sourceVec,charges,H] <;>ring
theorem measured_mgf(N k:ℕ)(b:ℝ):
    mgf (fun y:ℝ ↦y) (characterMeasure N k) b=extU N k (b/(2*sqrt N))*partition N:=by
  unfold mgf characterMeasure
  rw [integral_finsetSum_measure (fun s _ ↦marked_exp_i s b)]
  simp_rw [marked_exp]
  unfold extU
  rw [div_mul_cancel₀ _ (partition_pos N).ne']
def sourceRate(N k:ℕ)(b:ℝ):ℝ:=
  (cgf (fun y:ℝ ↦y) (characterMeasure N k) b-log (partition N))/N
theorem source_pos {N:ℕ}(h:cartan N):0<sourceIntegral h:=by
  have M:weylMeasure N≠0:=by
    intro E
    have H:=measure_one N
    rw [E,integral_zero_measure] at H
    exact (partition_pos N).ne' H.symm
  have H:Integrable (fun x ↦exp ((1:ℝ)*lin h x)) (weylMeasure N):=by simpa using finite_exp h
  have Z:=mgf_pos' M H
  rw [mgf_eq] at Z
  simpa using Z
theorem exterior_pos {N k:ℕ}(K:k≤N)(b:ℝ):0<extU N k b:=by
  unfold extU
  have H:((univ:Finset (Fin N)).powersetCard k).Nonempty:=by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact Nat.choose_pos K
  exact div_pos (Finset.sum_pos (fun s _ ↦source_pos (charges s b)) H) (partition_pos N)
theorem sourceRate_actual {N k:ℕ}(N0:0<N)(K:k≤N){b:ℝ}(B:0<b):
    sourceRate N k b=log (extU N k (sqrt ((b^2/4)/N)))/N:=by
  have P:0<(N:ℝ):=by positivity
  have R:sqrt ((b^2/4)/N)=b/(2*sqrt N):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),div_pow,mul_pow,sq_sqrt P.le]
    field_simp [P.ne'] <;>ring
  unfold sourceRate cgf
  rw [R,measured_mgf,log_mul (exterior_pos K _).ne' (partition_pos N).ne']
  ring
theorem cgf_smooth(N k:ℕ):ContDiff ℝ 2 (cgf (fun y:ℝ ↦y) (characterMeasure N k)):=by
  apply contDiff_iff_contDiffAt.2
  intro b
  have H:b∈interior (integrableExpSet (fun y:ℝ ↦y) (characterMeasure N k)):=by rw [exp_all];simp
  exact (analyticAt_cgf H).contDiffAt
theorem cgf_convex(N k:ℕ):ConvexOn ℝ univ (cgf (fun y:ℝ ↦y) (characterMeasure N k)):=by
  have C:=cgf_smooth N k
  apply convexOn_univ_of_deriv2_nonneg (C.differentiable (by norm_num)) C.differentiable_deriv_two
  intro b
  have H:b∈interior (integrableExpSet (fun y:ℝ ↦y) (characterMeasure N k)):=by rw [exp_all];simp
  rw [←iteratedDeriv_eq_iterate,iteratedDeriv_two_cgf_eq_integral H]
  exact div_nonneg (integral_nonneg (fun _ ↦by positivity)) mgf_nonneg
theorem sourceRate_convex(N k:ℕ):ConvexOn ℝ univ (sourceRate N k):=by
  have H:=ConvexOn.smul (inv_nonneg.mpr (Nat.cast_nonneg N : (0:ℝ)≤N))
    ((cgf_convex N k).add_const (-log (partition N)))
  unfold sourceRate
  convert H using 1
  ext b;simp [smul_eq_mul,sub_eq_add_neg,div_eq_mul_inv,mul_comm]
theorem sourceRate_diff(N k:ℕ):Differentiable ℝ (sourceRate N k):=by
  intro b
  have D: DifferentiableAt ℝ (cgf (fun y:ℝ ↦y) (characterMeasure N k)) b:=
    ((cgf_smooth N k).differentiable (by norm_num)) b
  exact (D.sub_const _).div_const _
#print axioms measured_mgf
#print axioms sourceRate_actual
#print axioms sourceRate_convex
#print axioms sourceRate_diff
end AdS5CFT4.Localization.CanonicalD5Response
