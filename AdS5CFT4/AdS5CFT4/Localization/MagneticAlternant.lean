import AdS5CFT4.Localization.MagneticOscillator
/-! # The two displaced Weyl alternants and exact phase cancellation at every rank
Opposite pole phases combine in a product of independent Gaussian Hermite
matrix elements. Both permutations occupy precisely degrees 0,...,N−1.
This proves invariance of the full integrated N-body norm, not pointwise
in the eigenvalues and not by postulating duality. -/
open Polynomial Finset Matrix MeasureTheory
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.MagneticAlternant
open MagneticHermite MagneticOscillator
def A {N : ℕ} (B : cartan N) (z : ℂ) (x : cartan N) := (vandermonde (fun i ↦(x i:ℂ)+z*(B i:ℂ))).det
def W {N : ℕ} (B : cartan N) (z w : ℂ) := ∫x,A B z x*A B w x ∂gaussianCartan N
def sgn {N : ℕ} (p : Equiv.Perm (Fin N)) : ℂ := (p.sign:ℤ)
theorem expand_A {N : ℕ} (B : cartan N) (z : ℂ) (x : cartan N) :
    A B z x=∑p : Equiv.Perm (Fin N),sgn p*∏i,shift (p i) (z*(B i:ℂ)) (x i) := by
  unfold A
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j : Fin N ↦H j)
    (fun j ↦degree j) (fun j ↦monic j),←Matrix.det_transpose,Matrix.det_apply'];rfl

def sector {N : ℕ} (B : cartan N) (z w : ℂ) (p q : Equiv.Perm (Fin N)) (x : cartan N) :=
  (sgn p*sgn q)*∏i,pair (p i) (q i) (z*(B i:ℂ)) (w*(B i:ℂ)) (x i)
theorem expand_product {N : ℕ} (B : cartan N) (z w : ℂ) (x : cartan N) :
    A B z x*A B w x = ∑p : Equiv.Perm (Fin N),∑q : Equiv.Perm (Fin N),sector B z w p q x := by
  rw [expand_A,expand_A,sum_mul]
  apply sum_congr rfl;intro p _;rw [mul_sum]
  apply sum_congr rfl;intro q _;simp [sector,pair,prod_mul_distrib];ring

theorem sector_i {N : ℕ} (B : cartan N) (z w : ℂ) (p q : Equiv.Perm (Fin N)) :
    Integrable (sector B z w p q) (gaussianCartan N) :=
  (Integrable.fintype_prod (f:=fun i : Fin N ↦pair (p i) (q i) (z*(B i:ℂ)) (w*(B i:ℂ))) (fun i ↦pair_i ..)).const_mul _
theorem contractions {N : ℕ} (B : cartan N) (z w : ℂ) :
    W B z w=∑p : Equiv.Perm (Fin N),∑q : Equiv.Perm (Fin N),
      (sgn p*sgn q)*∏i,gram (p i) (q i) (z*(B i:ℂ)) (w*(B i:ℂ)) := by
  unfold W;simp_rw [expand_product]
  rw [integral_finsetSum _ (fun p _ ↦integrable_finsetSum _ (fun q _ ↦sector_i B z w p q))]
  simp_rw [integral_finsetSum _ (fun q _ ↦sector_i _ _ _ _ q),sector,integral_const_mul]
  apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _
  apply congrArg (fun c : ℂ ↦(sgn p*sgn q)*c)
  exact integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin N ↦stdGaussian) _

theorem balanced {N : ℕ} (B : cartan N) (z w s t : ℂ) (st : s*t=1) :
    W B (s*z) (t*w)=W B z w := by
  rw [contractions,contractions];apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _;apply congrArg (fun c : ℂ ↦(sgn p*sgn q)*c)
  simp_rw [mul_assoc s z,mul_assoc t w,phase st,prod_mul_distrib]
  have P : (∏i,s^(p i).val)=s^(∑i : Fin N,i.val) := by rw [Finset.prod_pow_eq_pow_sum];exact congrArg (fun k : ℕ ↦s^k) (Equiv.sum_comp p Fin.val)
  have Q : (∏i,t^(q i).val)=t^(∑i : Fin N,i.val) := by rw [Finset.prod_pow_eq_pow_sum];exact congrArg (fun k : ℕ ↦t^k) (Equiv.sum_comp q Fin.val)
  rw [P,Q,←mul_pow,st,one_pow,one_mul]

#print axioms balanced
end AdS5CFT4.Localization.MagneticAlternant
