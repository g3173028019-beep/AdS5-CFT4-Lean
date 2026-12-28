import AdS5CFT4.SUSY.FermionicTraceRank
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
/-! The actual color-trace subalgebra of a single traceless odd
adjoint is a quotient of an exterior algebra on N−1 candidate
odd primitive traces. This only bounds its dimension; it does not
assume invariant-theoretic generation or primitive independence. -/
noncomputable section
namespace AdS5CFT4.SUSY.FermionicTraceRank
open AdS5CFT4.Protected.FermionTrace Matrix Finset
open scoped Classical BigOperators

def oddWord (N : ℕ) (i : Fin (N-1)) : Fock N :=
  traceWord N (2*(i.val+1)+1)

lemma actual_odd_pass (N : ℕ) (i j : Fin (N-1)) :
  oddWord N i * oddWord N j = -(oddWord N j * oddWord N i) := by
  unfold oddWord
  have H := true_graded_trace_product N (2*(i.val+1)+1) (2*(j.val+1)+1)
  have P (m : ℕ) : (-1:ℂ)^(2*m+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
  rw [pow_mul,P,P,neg_smul,one_smul] at H
  exact H

def oddLin (N : ℕ) : (Fin (N-1) → ℂ) →ₗ[ℂ] Fock N where
  toFun v := ∑ i, v i • oddWord N i
  map_add' u v := by simp [add_smul,sum_add_distrib]
  map_smul' a v := by simp [smul_sum,smul_smul]

lemma odd_sum_square {A : Type*} [Ring A] [Algebra ℂ A] {I : Type*} [Fintype I]
    (w : I → A) (h : ∀ i j, w i * w j = -(w j * w i)) (v : I → ℂ) :
    (∑ i, v i • w i)*(∑ j, v j • w j) = 0 := by
  let y : A := ∑ i, v i • w i
  change y*y=0
  have expand : y*y= ∑ j,∑ i,(v j*v i) • (w i*w j) := by
    dsimp [y]
    simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,smul_sum,smul_smul]
  have E:y*y= -(y*y) := by
    rw [expand]
    calc
      _ = ∑ j,∑ i,(v j*v i) • (-(w j*w i)) := by
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro i _
        rw [h i j]
      _ = -(∑ j,∑ i,(v j*v i) • (w i*w j)) := by
        simp only [smul_neg,sum_neg_distrib]
        apply congrArg Neg.neg
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro i _
        rw [mul_comm (v j) (v i)]
  have H : (2:ℂ) • (y*y)=0 := by
    rw [show (2:ℂ)=1+1 by norm_num,add_smul,one_smul]
    exact add_eq_zero_iff_eq_neg.mpr E
  exact (smul_eq_zero.mp H).resolve_left (by norm_num)

lemma actual_linear_square (N : ℕ) (v : Fin (N-1) → ℂ) :
    oddLin N v * oddLin N v = 0 :=
  odd_sum_square (oddWord N) (actual_odd_pass N) v

def actualExterior (N : ℕ) :
    ExteriorAlgebra ℂ (Fin (N-1)→ℂ) →ₐ[ℂ] Fock N :=
  ExteriorAlgebra.lift ℂ ⟨oddLin N, actual_linear_square N⟩

theorem actual_generator (N : ℕ) (i : Fin (N-1)) :
  actualExterior N (ExteriorAlgebra.ι ℂ (Pi.single i 1)) = oddWord N i := by
  rw [actualExterior, ExteriorAlgebra.lift_ι_apply]
  change (∑ j, ((Pi.single i (1:ℂ)) : Fin (N-1) → ℂ) j • oddWord N j) = _
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem positive_trace_in_range (N k : ℕ) (hN : 0<N) (hk : 0<k) :
  trace (centered N^k) ∈ (actualExterior N).range := by
  by_cases hcut : 2*N≤k
  · rw [(actual_trace_cutoff N k hcut).2]; exact Subalgebra.zero_mem _
  · by_cases he : k%2=0
    · have E:k=2*(k/2):=by omega
      rw [E,all_centered_even_powers]
      have H:2*(k/2)=2*((k/2-1)+1):=by omega
      rw [H,show trace (mat N^(2*((k/2-1)+1)))=0 from all_even_traces N (k/2-1)]
      exact Subalgebra.zero_mem _
    · by_cases h1:k=1
      · subst k; rw [pow_one,traceless hN]; exact Subalgebra.zero_mem _
      · let i : Fin (N-1) := ⟨(k-3)/2,by omega⟩
        have E:k=2*(i.val+1)+1:=by dsimp [i]; omega
        rw [E,all_higher_odd_center_independent,← oddWord,← actual_generator]
        exact ⟨_,rfl⟩

#print axioms actualExterior
#print axioms actual_generator
#print axioms positive_trace_in_range
end AdS5CFT4.SUSY.FermionicTraceRank
