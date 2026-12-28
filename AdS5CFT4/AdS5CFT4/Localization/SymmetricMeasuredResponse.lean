import AdS5CFT4.Localization.SymmetricCenter
import AdS5CFT4.Localization.CanonicalD5Response
/-! # Actual finite-rank symmetric SU(N) Laplace response in the charge variable

For fixed N,k the measured Symᵏ character is a sum over ALL multiset
occupations (including repeated colours, each once). Project the
linear coefficient itself off the free centre and push forward the
real Weyl Gaussian; this produces a genuinely positive measure for
the exact SU(N) character in κ=k√λ/(4N). Its normalized log is smooth
and convex by the measured tilted variance, not by differentiation
of its large-N saddle. The parameter κ can be signed in the actual
Laplace transform; the physical coupling branch is κ>0.
-/
open Real MeasureTheory ProbabilityTheory Finset Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SymmetricMeasuredResponse
open SymmetricCharacter MassLinear

def sourceScale(N k:ℕ):ℝ:=2*sqrt N/k
def centeredCoeff {N k:ℕ}(p:Sym (Fin N) k)(t:ℝ):cartan N:=
  fun i ↦occupation p t i-(k:ℝ)*t/N
def sourceVec {N k:ℕ}(p:Sym (Fin N) k):cartan N:=centeredCoeff p (sourceScale N k)
def markedMeasure {N k:ℕ}(p:Sym (Fin N) k):Measure ℝ:=
  (weylMeasure N).map (lin (sourceVec p))
def characterMeasure(N k:ℕ):Measure ℝ:=
  ∑p:Sym (Fin N) k,markedMeasure p

theorem centered_exact {N k:ℕ}(p:Sym (Fin N) k)(t:ℝ):
    centeredIntegral p t=sourceIntegral (centeredCoeff p t):=by
  unfold centeredIntegral sourceIntegral
  apply integral_congr_ae
  filter_upwards with x
  rw [sourceWeight,←Real.exp_sum]
  congr 2
  unfold centeredCoeff traceFree
  simp_rw [mul_sub,sub_mul,sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
  rw [weight_sum]
  ring

theorem source_meas {N k:ℕ}(p:Sym (Fin N) k):Measurable (lin (sourceVec p)):=by
  unfold lin
  fun_prop

theorem scaled_lin {N k:ℕ}(p:Sym (Fin N) k)(b:ℝ)(x:cartan N):
    b*lin (sourceVec p) x=lin (fun i ↦b*sourceVec p i) x:=by
  unfold lin
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem coeff_scale {N k:ℕ}(p:Sym (Fin N) k)(b:ℝ):
    (fun i ↦b*sourceVec p i)=centeredCoeff p (b*sourceScale N k):=by
  ext i
  unfold sourceVec centeredCoeff occupation
  ring

theorem marked_exp_i {N k:ℕ}(p:Sym (Fin N) k)(b:ℝ):
    Integrable (fun y:ℝ ↦exp (b*y)) (markedMeasure p):=by
  unfold markedMeasure
  rw [integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop) (source_meas p).aemeasurable]
  refine (finite_exp (fun i ↦b*sourceVec p i)).congr (Filter.Eventually.of_forall (fun x ↦?_))
  simp only [Function.comp_apply,scaled_lin]

theorem exp_all(N k:ℕ):integrableExpSet (fun y:ℝ ↦y) (characterMeasure N k)=univ:=by
  ext b
  simp only [integrableExpSet,Set.mem_ofPred_eq,Set.mem_univ,iff_true,characterMeasure,integrable_finsetSum_measure]
  intro p _
  exact marked_exp_i p b

theorem marked_exp {N k:ℕ}(p:Sym (Fin N) k)(b:ℝ):
    (∫y:ℝ,exp (b*y) ∂markedMeasure p)=centeredIntegral p (b*sourceScale N k):=by
  rw [markedMeasure,integral_map (source_meas p).aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)]
  change mgf (lin (sourceVec p)) (weylMeasure N) b=_
  rw [mgf_eq,coeff_scale,centered_exact]

theorem measured_mgf(N k:ℕ)(b:ℝ):
    mgf (fun y:ℝ ↦y) (characterMeasure N k) b=wilsonSym N k (b*sourceScale N k)*(partition N*(dim N k:ℝ)):=by
  unfold mgf characterMeasure
  rw [integral_finsetSum_measure (fun p _ ↦marked_exp_i p b)]
  simp_rw [marked_exp]
  unfold wilsonSym charSU
  by_cases h:dim N k=0
  · have E:Fintype.card (Sym (Fin N) k)=0:=h
    have I:IsEmpty (Sym (Fin N) k):=Fintype.card_eq_zero_iff.mp E
    simp [h]
  · have D:(dim N k:ℝ)≠0:=by exact_mod_cast h
    field_simp [(partition_pos N).ne',D]

theorem wilson_pos {N k:ℕ}(N0:0<N)(t:ℝ):0<wilsonSym N k t:=by
  unfold wilsonSym charSU
  have D:0<(dim N k:ℝ):=by exact_mod_cast dim_pos N0 k
  have H:(univ:Finset (Sym (Fin N) k)).Nonempty:=by
    exact Finset.card_pos.mp (by rw [Finset.card_univ];exact dim_pos N0 k)
  apply div_pos (div_pos _ (partition_pos N)) D
  exact Finset.sum_pos (fun p _ ↦by rw [centered_exact];exact CanonicalD5Response.source_pos _) H

def rate(N k:ℕ)(b:ℝ):ℝ:=
  (cgf (fun y:ℝ ↦y) (characterMeasure N k) b-log (partition N*(dim N k:ℝ)))/N

theorem rate_actual {N k:ℕ}(N0:0<N)(b:ℝ):
    rate N k b=log (wilsonSym N k (b*sourceScale N k))/N:=by
  unfold rate cgf
  have D:0<(dim N k:ℝ):=by exact_mod_cast dim_pos N0 k
  rw [measured_mgf,log_mul (wilson_pos N0 _).ne' (mul_pos (partition_pos N) D).ne']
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

theorem rate_convex(N k:ℕ):ConvexOn ℝ univ (rate N k):=by
  have H:=ConvexOn.smul (inv_nonneg.mpr (Nat.cast_nonneg N : (0:ℝ)≤N))
    ((cgf_convex N k).add_const (-log (partition N*(dim N k:ℝ))))
  unfold rate
  convert H using 1
  ext b
  simp [smul_eq_mul,sub_eq_add_neg,div_eq_mul_inv,mul_comm]

theorem rate_diff(N k:ℕ):Differentiable ℝ (rate N k):=by
  intro b
  have D:DifferentiableAt ℝ (cgf (fun y:ℝ ↦y) (characterMeasure N k)) b:=
    ((cgf_smooth N k).differentiable (by norm_num)) b
  exact (D.sub_const _).div_const _

#print axioms centered_exact
#print axioms measured_mgf
#print axioms rate_actual
#print axioms rate_convex
#print axioms rate_diff
end AdS5CFT4.Localization.SymmetricMeasuredResponse
