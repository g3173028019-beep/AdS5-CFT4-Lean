import AdS5CFT4.Localization.LaguerreWilson

/-! # Finite-rank multiplicative observables of the localized Weyl measure
A direct Andréief identity for arbitrary Hermite-integrable tests f:
the measured N-body multiplicative observable is the determinant of the
one-particle multiplication operator compressed to occupied Hermite modes.
Neither independence of eigenvalues nor a determinantal process is assumed. -/
open MeasureTheory ProbabilityTheory Polynomial Finset Matrix
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.WilsonMultiplicative

def hfun (i : ℕ) (z : ℝ) : ℝ := (hermiteR i).eval z

def Admissible (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ i j : Fin N, Integrable (fun z ↦ hfun i z*hfun j z*f z) stdGaussian

def gram (N : ℕ) (f : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ ∫ z, hfun i z*hfun j z*f z ∂stdGaussian

def compressed (N : ℕ) (f : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ gram N f i j / (i.val.factorial:ℝ)

def observable (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ x : cartan N, weylWeight x*∏ i, f (x i) ∂gaussianCartan N)/partition N

private theorem detH {N : ℕ} (x : cartan N) : (Matrix.vandermonde x).det =
    ∑ p : Equiv.Perm (Fin N), eps p*∏ i, hfun (p i) (x i) := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun j : Fin N ↦ hermiteR j.val)
    (fun j ↦ hermiteR_natDegree j.val) (fun j ↦ hermiteR_monic j.val),
    ←Matrix.det_transpose,Matrix.det_apply']
  rfl

private def sector {N : ℕ} (p q : Equiv.Perm (Fin N)) (f : ℝ → ℝ) (x : cartan N) :=
  eps p*eps q*∏ i, (hfun (q i) (x i)*hfun (p i) (x i)*f (x i))

private theorem expand {N : ℕ} (f : ℝ → ℝ) (x : cartan N) :
    weylWeight x*(∏ i, f (x i))=∑ p : Equiv.Perm (Fin N),∑ q : Equiv.Perm (Fin N),sector p q f x := by
  rw [weylWeight,pow_two,detH]
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl;intro p _
  rw [sum_mul]
  apply sum_congr rfl;intro q _
  simp [sector,prod_mul_distrib];ring

private theorem sector_int {N : ℕ} {f : ℝ → ℝ} (hf : Admissible N f) (p q : Equiv.Perm (Fin N)) :
    Integrable (sector p q f) (gaussianCartan N) :=
  (Integrable.fintype_prod (f:=fun i : Fin N ↦ fun z : ℝ ↦ hfun (q i) z*hfun (p i) z*f z)
    (fun i ↦ hf (q i) (p i))).const_mul _

private theorem sector_integral {N : ℕ} (p q : Equiv.Perm (Fin N)) (f : ℝ → ℝ) :
    (∫ x, sector p q f x ∂gaussianCartan N)=eps p*eps q*∏ i, gram N f (q i) (p i) := by
  unfold sector gram
  rw [integral_const_mul]
  congr 1
  exact integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin N ↦ stdGaussian)
    (fun i : Fin N ↦ fun z : ℝ ↦ hfun (q i) z*hfun (p i) z*f z)

private theorem row {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (p : Equiv.Perm (Fin N)) :
    (∑ q : Equiv.Perm (Fin N),eps p*eps q*∏ i, G (q i) (p i))=G.det := by
  calc
    _=eps p*(G.submatrix id p).det := by
      rw [Matrix.det_apply',mul_sum];apply sum_congr rfl;intro q _
      simp only [Matrix.submatrix_apply,id_eq,mul_assoc]
    _=_ := by
      rw [Matrix.det_permute']
      change eps p*(eps p*G.det)=G.det
      rw [←mul_assoc,show eps p*eps p=1 by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit,one_mul]

theorem andreief {N : ℕ} {f : ℝ → ℝ} (hf : Admissible N f) :
    (∫ x : cartan N, weylWeight x*∏ i, f (x i) ∂gaussianCartan N)=N.factorial*(gram N f).det := by
  simp_rw [expand]
  rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ sector_int hf p q))]
  simp_rw [integral_finsetSum _ (fun q _ ↦ sector_int hf _ q),sector_integral,row]
  simp [Fintype.card_perm]

theorem observable_det {N : ℕ} {f : ℝ → ℝ} (hf : Admissible N f) :
    observable N f=(compressed N f).det := by
  have mat : gram N f=Matrix.diagonal (fun i : Fin N ↦ (i.val.factorial:ℝ))*compressed N f := by
    ext i j;simp [Matrix.diagonal_mul,compressed];field_simp
  rw [observable,andreief hf,partition_exact,mat,Matrix.det_mul,Matrix.det_diagonal]
  change _ = _
  field_simp [(normProduct_pos N).ne',Nat.factorial_ne_zero]
  simp [normProduct,mul_comm]

theorem admissible_exp (N : ℕ) (t : ℝ) : Admissible N (fun z ↦ Real.exp (t*z)) := by
  intro i j
  simpa only [hfun,Polynomial.eval_mul] using integrable_gaussianPoly (hermiteR i*hermiteR j) t

theorem gram_exp (N : ℕ) (t : ℝ) (i j : Fin N) :
    gram N (fun z ↦ Real.exp (t*z)) i j=hermiteGram i j t := by
  simp [gram,hermiteGram,gaussianPoly,hfun]

#print axioms andreief
#print axioms observable_det
end AdS5CFT4.Localization.WilsonMultiplicative
