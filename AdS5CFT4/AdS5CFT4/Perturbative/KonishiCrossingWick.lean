import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Literal leading disconnected (generalized-free) contraction of
two **real orthonormal** half-BPS scalar polarization states.
Both cross contractions survive. The source large-N factorization
is used, not an assertion of the complete finite-N four-point Gram.
This fixes the distinction between unit radial norm and an OPE
convention in the extremal singlet mixing problem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiCrossing
open Real Finset

def kr {M : ℕ} (i j : Fin M) : ℝ := if i=j then 1 else 0
def wick {M : ℕ} (i j k l : Fin M) : ℝ :=
  kr i k*kr j l+kr i l*kr j k

def gram {M : ℕ} (A B : Fin M→Fin M→ℝ) :=
  ∑ i,∑ j,∑ k,∑ l,A i j*B k l*wick i j k l

theorem wick_reduce {M : ℕ} (B : Fin M→Fin M→ℝ) (i j : Fin M) :
    (∑ k,∑ l,B k l*wick i j k l)=B i j+B j i := by
  classical
  unfold wick
  simp_rw [mul_add,Finset.sum_add_distrib,kr]
  simp only [mul_ite,mul_one,mul_zero]
  simp

theorem gram_reduce {M : ℕ} (A B : Fin M→Fin M→ℝ) :
    gram A B=∑ i,∑ j,A i j*(B i j+B j i) := by
  unfold gram
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp_rw [mul_assoc,←Finset.mul_sum]
  rw [wick_reduce]

/-- Polarized singlet from the actual invariant metric. -/
def singlet (M : ℕ) (i j : Fin M) := kr i j/sqrt (2*(M:ℝ))
def paperSinglet (M : ℕ) (i j : Fin M) := kr i j/sqrt (M:ℝ)

theorem kr_sq_sum (M : ℕ) : (∑ i:Fin M,∑ j:Fin M,kr i j^2)=(M:ℝ) := by
  classical
  simp [kr,ite_pow]

theorem kr_symm {M : ℕ} (i j : Fin M) : kr i j=kr j i := by simp [kr,eq_comm]

theorem singlet_norm (M : ℕ) (H : 0<M) : gram (singlet M) (singlet M)=1 := by
  have M0 : 0<(M:ℝ):=by exact_mod_cast H
  rw [gram_reduce]
  unfold singlet
  simp_rw [←kr_symm]
  simp_rw [show ∀ i j : Fin M, kr i j/sqrt (2*(M:ℝ))*(kr i j/sqrt (2*(M:ℝ))+kr i j/sqrt (2*(M:ℝ)))=
    (2/(sqrt (2*(M:ℝ)))^2)*kr i j^2 by intros;ring]
  simp_rw [←Finset.mul_sum]
  rw [kr_sq_sum,Real.sq_sqrt (by positivity)]
  field_simp [M0.ne']

theorem paper_norm (M : ℕ) (H : 0<M) : gram (paperSinglet M) (paperSinglet M)=2 := by
  have M0 : 0<(M:ℝ):=by exact_mod_cast H
  rw [gram_reduce]
  unfold paperSinglet
  simp_rw [←kr_symm]
  simp_rw [show ∀ i j : Fin M, kr i j/sqrt (M:ℝ)*(kr i j/sqrt (M:ℝ)+kr i j/sqrt (M:ℝ))=
    (2/(sqrt (M:ℝ))^2)*kr i j^2 by intros;ring]
  simp_rw [←Finset.mul_sum]
  rw [kr_sq_sum,Real.sq_sqrt M0.le]
  field_simp [M0.ne']

/-- Raw single-pair residue times the invariant delta. -/
def sourceOverlap {M : ℕ} (A : Fin M→Fin M→ℝ) (c : ℝ) :=
  ∑ i,∑ j,A i j*(c*kr i j)

theorem singlet_overlap (M : ℕ) (H : 0<M) (c : ℝ) :
    sourceOverlap (singlet M) c=c*(M:ℝ)/sqrt (2*(M:ℝ)) := by
  unfold sourceOverlap singlet
  simp_rw [show ∀ i j:Fin M, kr i j/sqrt (2*(M:ℝ))*(c*kr i j)=
    (c/sqrt (2*(M:ℝ)))*kr i j^2 by intros;ring,←Finset.mul_sum]
  rw [kr_sq_sum]
  ring

/-- Matrix form of the independent leading generalized-free
three-point contraction of two single-particle polarizations. -/
def external {M : ℕ} (u v : Fin M→ℝ) (A : Fin M→Fin M→ℝ) :=
  ∑ i,∑ j,u i*v j*(A i j+A j i)

theorem external_singlet (M : ℕ) (u v : Fin M→ℝ) :
    external u v (singlet M)=2/sqrt (2*(M:ℝ))*(∑ i,u i*v i) := by
  classical
  unfold external singlet
  simp_rw [←kr_symm]
  simp_rw [show ∀ i j:Fin M, u i*v j*(kr i j/sqrt (2*(M:ℝ))+kr i j/sqrt (2*(M:ℝ)))=
    (2/sqrt (2*(M:ℝ)))*(u i*v j*kr i j) by intros;ring,←Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [kr,mul_ite]

#print axioms gram_reduce
#print axioms singlet_norm
#print axioms paper_norm
#print axioms singlet_overlap
#print axioms external_singlet
end AdS5CFT4.Perturbative.KonishiCrossing
