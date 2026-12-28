import AdS5CFT4.Moduli.LLMRadialReduction
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
/-! Surjectivity of the actual power traces onto all symmetric Cartan
polynomials, over C. This uses Newton's identities constructively at
each degree and the fundamental theorem of symmetric polynomials; it
does not grant freeness at finite N. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open scoped BigOperators
theorem power_mem(N k:ℕ):psum (Fin N) ℂ k∈(E N).range:=⟨X k,cartan_letter N k⟩
theorem elementary_mem(N k:ℕ):esymm (Fin N) ℂ k∈(E N).range:=by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih=>
    by_cases h:k=0
    · subst k;simp [esymm]
    let B:Subalgebra ℂ (P N):=(E N).range
    have s:(k:P N)*esymm (Fin N) ℂ k∈B:=by
      rw [mul_esymm_eq_sum];apply B.mul_mem (B.pow_mem (B.neg_mem B.one_mem) _)
      apply B.sum_mem;intro a ha
      apply B.mul_mem (B.mul_mem (B.pow_mem (B.neg_mem B.one_mem) _) (ih _ (mem_filter.mp ha).2))
      exact power_mem N a.2
    have c:C ((k:ℂ)⁻¹)∈B:=B.algebraMap_mem _
    have d:=B.mul_mem c s
    have v:(k:P N)=C (k:ℂ):=by simp
    rw [←mul_assoc,v,←map_mul,inv_mul_cancel₀ (by exact_mod_cast h),map_one,one_mul] at d
    exact d
theorem symmetric_mem(N:ℕ)(F:P N)(h:F.IsSymmetric):F∈(E N).range:=by
  let s:symmetricSubalgebra (Fin N) ℂ:=⟨F,h⟩
  let iso:=esymmAlgEquiv (Fin N) ℂ (Fintype.card_fin N)
  let f:=iso.symm s
  have e:aeval (fun i:Fin N↦esymm (Fin N) ℂ (i.val+1)) f=F:=by
    have z:=congrArg Subtype.val (iso.apply_symm_apply s)
    change (esymmAlgEquiv (Fin N) ℂ (Fintype.card_fin N) f).val=F at z
    rw [esymmAlgEquiv_apply,esymmAlgHom_apply] at z;exact z
  rw [←e]
  generalize f=q
  induction q using MvPolynomial.induction_on with
  | C c=>rw [aeval_C];exact (E N).range.algebraMap_mem c
  | add p q hp hq=>rw [map_add];exact (E N).range.add_mem hp hq
  | mul_X p n hp=>rw [map_mul,aeval_X];exact (E N).range.mul_mem hp (elementary_mem N _)
#print axioms symmetric_mem
end AdS5CFT4.Moduli.LLM.Radial
