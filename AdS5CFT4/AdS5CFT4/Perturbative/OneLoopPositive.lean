import AdS5CFT4.Perturbative.TraceProduct
import AdS5CFT4.Perturbative.BargmannTransport

/-! # Finite-rank Hermiticity, positivity, and the one-loop zero-mode criterion

For all holomorphic polynomials (hence also genuine multitrace invariants),
the stripped vertex with the physical minus sign factors into adjoint squares
in the *actual* free two-flavor Gaussian inner product. Nonplanar joins do not
spoil positivity; the zero criterion is exact at finite N and at one loop.
No interacting Hilbert-space inner product or nonrenormalization is assumed. -/
namespace AdS5CFT4.Perturbative
open Matrix
open AdS5CFT4.Protected.Gaussian (inner inner_coeff self_pos)
open AdS5CFT4.Perturbative.BargmannTransport
open scoped BigOperators ComplexConjugate
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def lowerPair (i j : ι) (p : Pol ι ℂ) : Pol ι ℂ := -derivativeComm p j i
noncomputable def colorPair (i j : ι) : Pol ι ℂ :=
  (comm (letter false) (letter true) : Mat ι (Pol ι ℂ)) i j

theorem oneLoop_normal_sum (p : Pol ι ℂ) :
    oneLoop p = ∑ i : ι, ∑ j : ι, colorPair i j * lowerPair i j p := by
  simp only [oneLoop,colorPair,lowerPair,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    mul_neg,Finset.sum_neg_distrib]

theorem adjoint_color_pair (i j : ι) (p q : Pol ι ℂ) :
    inner (colorPair i j * p) q = inner p (lowerPair i j q) := by
  simp only [colorPair, comm, Matrix.sub_apply, Matrix.mul_apply, sub_mul,Finset.sum_mul,
    BargmannTransport.inner_sub_left,inner_sum_left,letter,mul_assoc,actual_adjoint,lowerPair,derivativeComm,
    part,←Finset.sum_neg_distrib,neg_sub,inner_sum_right,BargmannTransport.inner_sub_right,Finset.sum_sub_distrib]

/-- Exact Gram identity in a positive Gaussian probability measure. Keeping N
finite and keeping trace products do not change this factorization. -/
theorem oneLoop_gram (p q : Pol ι ℂ) :
    inner (oneLoop p) q = ∑ i, ∑ j, inner (lowerPair i j p) (lowerPair i j q) := by
  rw [oneLoop_normal_sum]
  simp only [inner_sum_left,adjoint_color_pair]

theorem oneLoop_hermitian (p q : Pol ι ℂ) :
    inner (oneLoop p) q = inner p (oneLoop q) := by
  rw [oneLoop_gram,←inner_conj (oneLoop q) p,oneLoop_gram]
  simp only [map_sum,inner_conj]

theorem gaussian_nonneg (q : Pol ι ℂ) : 0 ≤ (inner q q).re := by
  by_cases h : q=0
  · simp [h,inner_coeff]
  · exact (self_pos q h).le

theorem oneLoop_positive (p : Pol ι ℂ) : 0 ≤ (inner p (oneLoop p)).re := by
  rw [←oneLoop_hermitian,oneLoop_gram]
  simp only [Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => gaussian_nonneg _))

/-- No cancellations between different index pairs can hide a positive mode.
The finite-rank zero space consists exactly of simultaneous pair-derivative
commutator kernels. This is a *one-loop* zero criterion, not an all-loop BPS claim. -/
theorem oneLoop_kernel (p : Pol ι ℂ) :
    oneLoop p = 0 ↔ ∀ i j : ι, lowerPair i j p = 0 := by
  constructor
  · intro h i j
    by_contra bad
    have pos : 0 < (inner (oneLoop p) p).re := by
      rw [oneLoop_gram]
      simp only [Complex.re_sum]
      apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg (fun l _ => gaussian_nonneg _))
      exact ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun l _ => gaussian_nonneg _) ⟨j, Finset.mem_univ _,self_pos _ bad⟩⟩
    simp [h,inner_coeff] at pos
  · intro h
    simp [oneLoop_normal_sum,h]

end AdS5CFT4.Perturbative
#print axioms AdS5CFT4.Perturbative.oneLoop_hermitian
#print axioms AdS5CFT4.Perturbative.oneLoop_positive
#print axioms AdS5CFT4.Perturbative.oneLoop_kernel
