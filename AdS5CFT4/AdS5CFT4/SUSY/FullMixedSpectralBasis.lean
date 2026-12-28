import AdS5CFT4.SUSY.FullMixedTraceQuotient
import Mathlib.Analysis.InnerProductSpace.Spectrum
/-! The genuine finite-color, finite-letter, homogeneous trace quotient has a
positive measured Fock inner product. Construct that norm from the already
verified Gram rather than assuming Euclidean coordinate orthogonality.
Spectral completeness is then meaningful on the physical quotient, not the
possibly overcomplete formal trace-tag space. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical

@[instance_reducible] def measuredCore (K L N m:ℕ) : InnerProductSpace.Core ℂ (TraceQuot K L N m) where
  inner := quotientGram
  conj_inner_symm x y := gram_hermitian _ _
  re_inner_nonneg x := gram_nonneg _
  add_left x y z := by
    unfold quotientGram
    rw [map_add,gram_add_left]
  smul_left x y r := by
    unfold quotientGram
    rw [map_smul,gram_smul_left]
    rfl
  definite x hx := by
    by_contra hn
    have E:=quotientGram_pos x hn
    rw [hx,Complex.zero_re] at E
    exact (lt_irrefl 0) E

theorem measured_spectral_basis {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ) (hh:spinHerm h) :
    ∃ B:Module.Basis (Fin (Module.finrank ℂ (TraceQuot K L N m))) ℂ (TraceQuot K L N m),
      ∃ E:Fin (Module.finrank ℂ (TraceQuot K L N m))→ℝ,
        (∀i j,quotientGram (B i) (B j)=if i=j then 1 else 0) ∧
        (∀i,physicalH h (B i)=(E i:ℂ) • B i) ∧ Antitone E := by
  let V:=TraceQuot K L N m
  letI : InnerProductSpace.Core ℂ V:=measuredCore K L N m
  letI : NormedAddCommGroup V:=InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ V:=InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ V)
  have H:(physicalH h:Module.End ℂ V).IsSymmetric := fun x y=>physical_adjoint h hh x y
  let B:=H.eigenvectorBasis rfl
  refine ⟨B.toBasis,H.eigenvalues rfl,?_,?_,H.eigenvalues_antitone rfl⟩
  · intro i j
    exact orthonormal_iff_ite.mp B.orthonormal i j
  · intro i
    exact H.apply_eigenvectorBasis rfl i

#print axioms measuredCore
#print axioms measured_spectral_basis
end AdS5CFT4.SUSY.FullMixed
