import AdS5CFT4.Localization.CuspLadderBirmanSymmetric
import AdS5CFT4.Localization.CuspLadderBirmanContinuity
/-! The actual real symmetric compact operator has a nonnegative
eigenvector attaining its positive norm whenever that norm is nonzero.
The compact-operator Fredholm theorem is used for the nonzero
spectral point, then actual kernel positivity promotes its modulus
to the positive top eigenvector. -/
noncomputable section
open Real Set Filter MeasureTheory Module.End
open scoped Topology ENNReal InnerProductSpace
namespace AdS5CFT4.Localization.LadderBirman
variable (μ:Measure ℝ) [IsProbabilityMeasure μ]

lemma hilbert_nontrivial:Nontrivial (Hilbert μ):=by
  refine ⟨⟨oneVector μ,0,?_⟩⟩
  intro E
  have H:=congrArg norm E
  rw [oneVector_norm,norm_zero] at H
  norm_num at H

theorem norm_spectral_or(a:ℝ):
    ‖operator μ a‖∈spectrum ℝ (operator μ a) ∨ -‖operator μ a‖∈spectrum ℝ (operator μ a):=by
  letI:=hilbert_nontrivial μ
  let T:=operator μ a
  change ‖T‖∈spectrum ℝ T ∨ -‖T‖∈spectrum ℝ T
  by_contra! H
  have A:algebraMap ℝ ℝ ‖T‖∈resolventSet ℝ T:=by
    simpa [spectrum,Set.mem_compl_iff] using H.1
  have B:-(algebraMap ℝ ℝ ‖T‖)∈resolventSet ℝ T:=by
    simpa [spectrum,Set.mem_compl_iff] using H.2
  rcases T.abs_rayleighQuotient_le_of_norm_mem_resolventSet A B with ⟨ε,E,L⟩
  have Q:‖T‖≤‖T‖-ε:=by
    calc
      _=(⨆f,|T.rayleighQuotient f|):=T.norm_eq_iSup_rayleighQuotient (operator_symmetric μ a)
      _≤_:=ciSup_le L
  linarith

lemma eigen_modulus(a:ℝ)(f:Hilbert μ)(N:0<‖operator μ a‖)
    (H:|inner ℝ (operator μ a f) f| =‖operator μ a‖*‖f‖^2):
    operator μ a |f|=‖operator μ a‖ • |f|:=by
  let v:Hilbert μ:=|f|
  let T:=operator μ a
  have L:‖T‖*‖v‖^2 ≤ inner ℝ (T v) v:=by
    dsimp only [T,v]
    rw [abs_norm,←H]
    exact abs_pairing μ a f
  have U:inner ℝ (T v) v≤‖T‖*‖v‖^2:=by
    calc
      _≤‖T v‖*‖v‖:=real_inner_le_norm _ _
      _≤(‖T‖*‖v‖)*‖v‖:=mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _)
      _=_:=by ring
  have I:inner ℝ (T v) v=‖T‖*‖v‖^2:=le_antisymm U L
  have W:‖T v-‖T‖ • v‖^2≤0:=by
    rw [norm_sub_sq_real,real_inner_smul_right,I,norm_smul,Real.norm_of_nonneg (norm_nonneg T)]
    have P:=pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2
    nlinarith only [P]
  have Z:‖T v-‖T‖ • v‖=0:=by
    have F:=norm_nonneg (T v-‖T‖ • v)
    nlinarith only [F,W]
  exact sub_eq_zero.mp (norm_eq_zero.mp Z)

theorem positive_norm_eigenvector(a:ℝ)(A:0<a)(N:0<‖operator μ a‖):
    ∃f:Hilbert μ,f≠0 ∧ (∀ᵐx ∂μ,0≤f x) ∧ operator μ a f=‖operator μ a‖ • f:=by
  let T:=operator μ a
  have C:=operator_compact μ a A
  have D:Module.End.HasEigenvalue (T:Module.End ℝ (Hilbert μ)) ‖T‖ ∨ Module.End.HasEigenvalue (T:Module.End ℝ (Hilbert μ)) (-‖T‖):=by
    rcases norm_spectral_or μ a with H|H
    · exact Or.inl ((C.hasEigenvalue_iff_mem_spectrum N.ne').2 H)
    · exact Or.inr ((C.hasEigenvalue_iff_mem_spectrum (neg_ne_zero.mpr N.ne')).2 H)
  have R:∃f:Hilbert μ,f≠0 ∧ |inner ℝ (T f) f| =‖T‖*‖f‖^2:=by
    rcases D with V|V
    · rcases V.exists_hasEigenvector with ⟨f,F⟩
      refine ⟨f,F.2,?_⟩
      have J:T f=‖T‖ • f:=F.apply_eq_smul
      rw [J,real_inner_smul_left,real_inner_self_eq_norm_sq,abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    · rcases V.exists_hasEigenvector with ⟨f,F⟩
      refine ⟨f,F.2,?_⟩
      have J:T f=(-‖T‖) • f:=F.apply_eq_smul
      rw [J,real_inner_smul_left,real_inner_self_eq_norm_sq,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
  rcases R with ⟨f,F,H⟩
  refine ⟨|f|,?_,?_,eigen_modulus μ a f N H⟩
  · intro Z
    have W:=congrArg norm Z
    rw [abs_norm,norm_zero] at W
    exact F (norm_eq_zero.mp W)
  · filter_upwards [Lp.coeFn_abs f] with x X
    rw [X]
    exact abs_nonneg _

#print axioms positive_norm_eigenvector
end AdS5CFT4.Localization.LadderBirman
