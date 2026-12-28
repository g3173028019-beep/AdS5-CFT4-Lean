import AdS5CFT4.SUSY.CompactMomentDensity
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! Every measured polynomial basis of successive degrees determines
the same actual compact density. The linear functional is defined by
integration against that density using genuine L¹ bounds. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Set Filter MeasureTheory Polynomial
open scoped Topology Classical

lemma actual_compact_poly_integrable{μ:Measure ℝ}{f:ℝ→ℝ}(I:Integrable f μ)
    (S:∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1)(p:ℝ[X]):
    Integrable (fun x=>f x*p.eval x) μ:=by
  obtain ⟨C,B⟩:=isCompact_Icc.exists_bound_of_continuousOn (p.continuous.continuousOn (s:=Icc (0:ℝ) 1))
  apply (I.norm.mul_const C).mono' (I.aestronglyMeasurable.mul p.continuous.measurable.aestronglyMeasurable)
  filter_upwards [S] with x hx
  change ‖f x*p.eval x‖≤‖f x‖*C
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (B _ hx) (norm_nonneg _)

def measuredPolynomial{μ:Measure ℝ}{f:ℝ→ℝ}(I:Integrable f μ)(S:∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1):ℝ[X] →ₗ[ℝ] ℝ where
  toFun p:=∫x,f x*p.eval x ∂μ
  map_add' p q:=by
    simp only [eval_add,mul_add]
    exact integral_add (actual_compact_poly_integrable I S p) (actual_compact_poly_integrable I S q)
  map_smul' c p:=by
    simp only [Polynomial.eval_smul,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (f _)]
    exact integral_const_mul c _

theorem actual_measured_basis_equal{μ:Measure ℝ}{f g:ℝ→ℝ}(I:Integrable f μ)(J:Integrable g μ)
    (S:∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1)(seq:Polynomial.Sequence ℝ)
    (H:∀n:ℕ,(∫x,f x*(seq n).eval x ∂μ)=(∫x,g x*(seq n).eval x ∂μ)):
    ∀p:ℝ[X],(∫x,f x*p.eval x ∂μ)=(∫x,g x*p.eval x ∂μ):=by
  let D:=measuredPolynomial I S-measuredPolynomial J S
  have C:Set.range seq⊆(LinearMap.ker D:Set ℝ[X]):=by
    rintro p ⟨n,rfl⟩
    change seq n ∈ LinearMap.ker D
    rw [LinearMap.mem_ker]
    change (∫x,f x*(seq n).eval x ∂μ)-(∫x,g x*(seq n).eval x ∂μ)=0
    exact sub_eq_zero.mpr (H n)
  have L:Submodule.span ℝ (Set.range seq)≤LinearMap.ker D:=Submodule.span_le.mpr C
  rw [seq.span (fun n=>IsUnit.mk0 _ (leadingCoeff_ne_zero.mpr (seq.ne_zero n)))] at L
  intro p
  have E:p∈LinearMap.ker D:=L Submodule.mem_top
  rw [LinearMap.mem_ker] at E
  exact sub_eq_zero.mp E

theorem actual_compact_polynomial_basis_determined(μ:Measure ℝ)[SigmaFinite μ]
    (S:∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1)(f g:ℝ→ℝ)(I:Integrable f μ)(J:Integrable g μ)
    (P:∀ᵐ x ∂μ,0≤f x)(Q:∀ᵐ x ∂μ,0≤g x)(seq:Polynomial.Sequence ℝ)
    (H:∀n:ℕ,(∫x,f x*(seq n).eval x ∂μ)=(∫x,g x*(seq n).eval x ∂μ)):f=ᵐ[μ]g:=by
  apply actual_compact_density_determined μ S f g I J P Q
  intro n
  simpa using actual_measured_basis_equal I J S seq H ((X:ℝ[X])^n)

#print axioms actual_measured_basis_equal
#print axioms actual_compact_polynomial_basis_determined
end AdS5CFT4.SUSY.CollinearCauchy
