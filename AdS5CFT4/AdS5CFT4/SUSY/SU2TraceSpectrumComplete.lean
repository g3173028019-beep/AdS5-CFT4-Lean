import AdS5CFT4.SUSY.SU2TraceSpectrumGrade
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Complete finite-rank nonprotected spectrum in every
two-complex-scalar SU(2) charge sector. Distinct true
eigenvalues give independence, all constructed vectors
belong to the original trace-charge sector, and its
finite spanning set has the same number of elements. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative.SU2Trace Finset MvPolynomial
open scoped BigOperators

def physicalLinear:P3→ₗ[ℂ]P3 where
  toFun:=physicalOp
  map_add':=physical_add
  map_smul' z p:=by simpa only [Algebra.smul_def,MvPolynomial.algebraMap_eq,RingHom.id_apply] using physical_scale z p

def towerFamily(p q r:ℕ)(i:Fin (min p q+1)):P3:=towerState p q r i

theorem levelValue_injective(p q r:ℕ):
    Function.Injective (fun i:Fin (min p q+1)=>levelValue (p+q+r) i):=by
  intro i j H
  apply Fin.ext
  have I:i.val≤min p q:=by have T:=i.isLt;omega
  have J:j.val≤min p q:=by have T:=j.isLt;omega
  have S:i.val+j.val≤p+q+r:=by omega
  have R: (i.val:ℝ)+(j.val:ℝ)≤(p+q+r:ℕ):=by exact_mod_cast S
  have E:4*(i.val:ℝ)*(2*(p+q+r:ℕ)-2*(i.val:ℝ)+1)=
      4*(j.val:ℝ)*(2*(p+q+r:ℕ)-2*(j.val:ℝ)+1):=by
    simpa [levelValue,Complex.mul_re,Complex.add_re,Complex.sub_re] using congrArg Complex.re H
  have Q:((i.val:ℝ)-(j.val:ℝ))*(2*(p+q+r:ℕ)-2*((i.val:ℝ)+(j.val:ℝ))+1)=0:=by
    linear_combination E/4
  have U:2*(p+q+r:ℕ)-2*((i.val:ℝ)+(j.val:ℝ))+1≠0:=by linarith
  have Z:(i.val:ℝ)=(j.val:ℝ):=sub_eq_zero.mp ((mul_eq_zero.mp Q).resolve_right U)
  exact_mod_cast Z

theorem tower_independent(p q r:ℕ)(hr:r≤1):LinearIndependent ℂ (towerFamily p q r):=by
  apply Module.End.eigenvectors_linearIndependent' physicalLinear
    (fun i:Fin (min p q+1)=>levelValue (p+q+r) i) (levelValue_injective p q r)
  intro i
  have h:i.val≤min p q:=by have E:=i.isLt;omega
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,towerState_nonzero _ _ _ _⟩
  simpa [physicalLinear,towerFamily,Algebra.smul_def,MvPolynomial.algebraMap_eq] using
    towerState_eigen p q r i.val hr h

theorem tower_span_complete(p q r:ℕ)(hr:r≤1):
    Submodule.span ℂ (Set.range (towerFamily p q r))=gradeSpace p q r:=by
  have inc:Submodule.span ℂ (Set.range (towerFamily p q r))≤gradeSpace p q r:=by
    apply Submodule.span_le.mpr
    rintro f ⟨i,rfl⟩
    have h:i.val≤min p q:=by have E:=i.isLt;omega
    exact grade_space_covers p q r hr _ (tower_grade _ _ _ _ h)
  have dimEq:=finrank_span_eq_card (tower_independent p q r hr)
  have dimBound:Module.finrank ℂ (gradeSpace p q r)≤min p q+1:=by
    unfold gradeSpace
    letI := (Set.finite_range (traceMonoBasis p q r)).fintype
    refine (finrank_span_le_card (R:=ℂ) _).trans ?_
    rw [Set.toFinset_range]
    exact (Finset.card_image_le).trans (by simp)
  letI:Module.Finite ℂ (gradeSpace p q r):=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_le inc
  rw [dimEq,Fintype.card_fin]
  exact dimBound

/-- Every homogeneous trace polynomial is an actual
linear combination of precisely these physical eigenstates.
The coefficients are unique since the trace-coordinate
evaluation is faithful and the eigenvectors independent. -/
theorem actual_full_eigenbasis(p q r:ℕ)(hr:r≤1):
    LinearIndependent ℂ (towerFamily p q r) ∧
    Submodule.span ℂ (Set.range (towerFamily p q r))=
      weightedHomogeneousSubmodule ℂ wABC (2*p+r,2*q+r) ∧
    ∀i:Fin (min p q+1), physicalOp (towerFamily p q r i)=
      MvPolynomial.C (levelValue (p+q+r) i)*(towerFamily p q r i):=by
  refine ⟨tower_independent p q r hr, (tower_span_complete p q r hr).trans (actual_grade_space p q r hr),?_⟩
  intro i
  have h:i.val≤min p q:=by have E:=i.isLt;omega
  exact towerState_eigen p q r i.val hr h

#print axioms tower_independent
#print axioms tower_span_complete
#print axioms actual_full_eigenbasis
end AdS5CFT4.SUSY.SU2TraceSpectrum
