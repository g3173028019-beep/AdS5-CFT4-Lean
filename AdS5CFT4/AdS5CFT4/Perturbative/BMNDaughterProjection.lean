import AdS5CFT4.Perturbative.BMNModeSplit
import AdS5CFT4.Perturbative.BMNSpectralBasis
/-! # Daughter wave in the actual trace subspace, and measured cyclic
Fourier covector. The three-color separation certificate makes the
covector well-defined even when two gap labels represent the same trace.
This is the algebraic planar daughter basis, not its finite-N Wick Gram. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Finset Module
set_option linter.unusedSectionVars false
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def daughterStep (J k:ℕ) (r:Fin (J+1)):traceSpace (ι:=ι) (J-k):=
    traceVector (J-k) ((r:ℕ)-k) (by have :=r.isLt;omega)-
    traceVector (J-k) ((r:ℕ)-1-k) (by have :=r.isLt;omega)
def daughterVector (J k:ℕ) (z:ℂ):traceSpace (ι:=ι) (J-k):=
    ∑ r:Fin (J+1),if k<(r:ℕ) then phase z (r:ℕ)•daughterStep J k r else 0
theorem daughterStep_coe (J k:ℕ) (r:Fin (J+1)) (H:k<(r:ℕ)):
    (daughterStep (ι:=ι) J k r:Pol ι ℂ)=two ((r:ℕ)-k) (J-(r:ℕ))-
      two ((r:ℕ)-1-k) (J-(r:ℕ)+1):=by
  simp only [daughterStep,Submodule.coe_sub,traceVector]
  rw [show J-k-((r:ℕ)-k)=J-(r:ℕ) by have :=r.isLt;omega,
    show J-k-((r:ℕ)-1-k)=J-(r:ℕ)+1 by have :=r.isLt;omega]
theorem daughterVector_coe (J k:ℕ) (z:ℂ):
    (daughterVector (ι:=ι) J k z:Pol ι ℂ)=daughterCut J k z:=by
  unfold daughterVector daughterCut
  simp only [Submodule.coe_sum]
  have E (r:Fin (J+1)):
    ((if k<(r:ℕ) then phase z (r:ℕ)•daughterStep J k r else 0:
       traceSpace (ι:=ι) (J-k)):Pol ι ℂ)=
    if k<(r:ℕ) then MvPolynomial.C (phase z (r:ℕ))*
      (two ((r:ℕ)-k) (J-(r:ℕ))-two ((r:ℕ)-1-k) (J-(r:ℕ)+1)) else 0:=by
    by_cases H:k<(r:ℕ)
    · simp only [H,ite_true,Submodule.coe_smul_of_tower,MvPolynomial.smul_eq_C_mul,daughterStep_coe J k r H]
    · simp [H]
  simp only [E]
  exact Fin.sum_univ_eq_sum_range (fun r:ℕ=>(if k<r then MvPolynomial.C (phase z r)*
    (two (r-k) (J-r)-two (r-1-k) (J-r+1)) else 0:Pol ι ℂ)) (J+1)
def daughterCovector (c:ThreeColors ι) (J:ℕ) (p:ℂ):traceSpace (ι:=ι) J→ₗ[ℂ] ℂ:=
    (wordBasis c J).constr ℂ (fun i:Gap J=>phase p (i:ℕ))
theorem covector_word (c:ThreeColors ι) (J r:ℕ) (R:r≤J) (p:ℂ) (P:p≠0) (H:p^(J+1)=1):
    daughterCovector c J p (traceVector J r R)=phase p r:=by
  by_cases A:r≤J/2
  · let i:Gap J:=⟨r,by omega⟩
    have E:wordBasis c J i=traceVector J r R:=by
      apply Subtype.ext
      rw [wordBasis_coe];rfl
    rw [←E]
    simp [daughterCovector,i]
  · let i:Gap J:=⟨J-r,by omega⟩
    have E:wordBasis c J i=traceVector J r R:=by
      apply Subtype.ext
      rw [wordBasis_coe]
      simp [i,cyclicFrame,traceVector,show J-(J-r)=r by omega,two_flip (J-r) r]
    rw [←E]
    simpa [daughterCovector,i] using reflect_phase J r R p P H
theorem actual_daughter_projection (c:ThreeColors ι) (J k:ℕ) (z p:ℂ) (P:p≠0) (H:p^(J-k+1)=1):
    daughterCovector c (J-k) p (daughterVector J k z)=
      ∑ r∈range (J+1),if k<r then phase z r*
        (phase p (r-k:ℕ)-phase p (r-1-k:ℕ)) else 0:=by
  unfold daughterVector
  rw [map_sum]
  have E (r:Fin (J+1)):
      daughterCovector c (J-k) p (if k<(r:ℕ) then phase z (r:ℕ)•daughterStep J k r else 0)=
      if k<(r:ℕ) then phase z (r:ℕ)*
        (phase p ((r:ℕ)-k:ℕ)-phase p ((r:ℕ)-1-k:ℕ)) else 0:=by
    by_cases B:k<(r:ℕ)
    · simp only [B,ite_true,map_smul,daughterStep,map_sub,covector_word _ _ _ _ _ P H,smul_eq_mul]
    · simp [B]
  simp only [E]
  exact Fin.sum_univ_eq_sum_range (fun r:ℕ=>if k<r then phase z r*
    (phase p (r-k:ℕ)-phase p (r-1-k:ℕ)) else 0) (J+1)
end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.actual_daughter_projection
