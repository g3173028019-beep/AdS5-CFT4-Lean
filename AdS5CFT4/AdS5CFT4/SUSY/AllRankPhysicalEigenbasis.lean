import AdS5CFT4.SUSY.FullMixedSpectralBasis
import AdS5CFT4.SUSY.AllRankColorSpectrum
/-! Actual real one-loop spectrum of the whole chosen finite-color
homogeneous gauge-singlet sector. The eigenvectors are literal
Fock polynomials, and the expansion coefficients are measured
Gram pairings. This applies at unstable finite rank as well as
stable rank, because the coordinate kernel is divided out.
The marked-letter density must describe the selected one-loop
physical sector; the theorem is not an all-loop spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open FullMixed Finset
open scoped BigOperators Classical
theorem full_physical_eigenbasis {K L N m:ℕ} (h:LPair K L→LPair K L→ℂ) (hh:spinHerm h) :
    ∃ F:Fin (Module.finrank ℂ (TraceQuot K L N m))→Mix K L N,
      ∃ E:Fin (Module.finrank ℂ (TraceQuot K L N m))→ℝ,
      (∀i,F i∈wordSpan K L N m∧∀a b:Fin N,G a b (F i)=0) ∧
      (∀i j,gram (F i) (F j)=if i=j then 1 else 0) ∧
      (∀i,H h (F i)=(E i:ℂ) • F i) ∧ Antitone E ∧
      (∀v:Mix K L N,(v∈wordSpan K L N m∧∀a b:Fin N,G a b v=0) →
        v=∑i,gram (F i) v • F i) := by
  obtain ⟨B,E,O,D,A⟩:=measured_spectral_basis (N:=N) (m:=m) h hh
  let F:=fun i=>traceReal K L N m (B i)
  refine ⟨F,E,?_,O,?_,A,?_⟩
  · intro i
    apply (physical_coordinate_complete (F i)).mpr
    exact ⟨B i,rfl,fun q Q=>real_injective K L N m Q⟩
  · intro i
    exact (physical_eigen_iff h (B i) (E i:ℂ)).mp (D i)
  · intro v hv
    obtain ⟨q,R,_⟩:=(physical_coordinate_complete v).mp hv
    have S : (∑i,B.repr q i • F i)=v:=by
      have W:=congrArg (traceReal K L N m) (B.sum_repr q)
      rw [map_sum,R] at W
      simpa only [map_smul,F] using W
    have P (i:Fin (Module.finrank ℂ (TraceQuot K L N m))):
        gram (F i) v=B.repr q i:=by
      rw [←S]
      change (gramRight (F i)) (∑j,B.repr q j • F j)=_
      simp only [map_sum,map_smul,gramRight,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
      change (∑j,B.repr q j * gram (F i) (F j))=_
      change ∀i j,gram (F i) (F j)=if i=j then 1 else 0 at O
      simp [O,eq_comm]
    simp only [P]
    exact S.symm

#print axioms full_physical_eigenbasis
end AdS5CFT4.SUSY.StableColor
