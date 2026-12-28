import AdS5CFT4.Localization.OrientifoldWilson
/-! # Andréief for the actual parity-selected oscillator filling
A direct finite-dimensional determinant formula for arbitrary integrable multiplicative
insertions in the already measured orthogonal root Gaussian. Retain all actual occupied
indices and their factorial norms; needed for the Spin(2n) and Spin(2n+1) line character. -/
open MeasureTheory ProbabilityTheory Polynomial Finset Matrix
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.OrientifoldAndreief
open SelectedHermiteIntegral

def hfun (i : ℕ) (z : ℝ) : ℝ := (hermiteR i).eval z

def Admissible {N : ℕ} (ν : Fin N → ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ i j : Fin N, Integrable (fun z ↦ hfun (ν i) z*hfun (ν j) z*f z) stdGaussian

def gram {N : ℕ} (ν : Fin N → ℕ) (f : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ ∫ z, hfun (ν i) z*hfun (ν j) z*f z ∂stdGaussian

def compressed {N : ℕ} (ν : Fin N → ℕ) (f : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ gram ν f i j / ((ν i).factorial:ℝ)

def observable {N : ℕ} (ν : Fin N → ℕ) (f : ℝ → ℝ) : ℝ :=
  (∫ x : cartan N, weight ν x*∏ i, f (x i) ∂gaussianCartan N)/part ν

private theorem detH {N : ℕ} (ν : Fin N → ℕ) (x : cartan N) : (SelectedHermiteIntegral.slater ν x).det =
    ∑ p : Equiv.Perm (Fin N), eps p*∏ i, hfun (ν (p i)) (x i) := by
  rw [←Matrix.det_transpose,Matrix.det_apply']
  rfl

private def sector {N : ℕ} (ν : Fin N → ℕ) (p q : Equiv.Perm (Fin N)) (f : ℝ → ℝ) (x : cartan N) :=
  eps p*eps q*∏ i, (hfun (ν (q i)) (x i)*hfun (ν (p i)) (x i)*f (x i))

private theorem expand {N : ℕ} (ν : Fin N → ℕ) (f : ℝ → ℝ) (x : cartan N) :
    weight ν x*(∏ i, f (x i))=∑ p : Equiv.Perm (Fin N),∑ q : Equiv.Perm (Fin N),sector ν p q f x := by
  rw [weight,pow_two,detH]
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl;intro p _
  rw [sum_mul]
  apply sum_congr rfl;intro q _
  simp [sector,prod_mul_distrib];ring

private theorem sector_int {N : ℕ} {f : ℝ → ℝ} (ν : Fin N → ℕ) (hf : Admissible ν f) (p q : Equiv.Perm (Fin N)) :
    Integrable (sector ν p q f) (gaussianCartan N) :=
  (Integrable.fintype_prod (f:=fun i : Fin N ↦ fun z : ℝ ↦ hfun (ν (q i)) z*hfun (ν (p i)) z*f z)
    (fun i ↦ hf (q i) (p i))).const_mul _

private theorem sector_integral {N : ℕ} (ν : Fin N → ℕ) (p q : Equiv.Perm (Fin N)) (f : ℝ → ℝ) :
    (∫ x, sector ν p q f x ∂gaussianCartan N)=eps p*eps q*∏ i, gram ν f (q i) (p i) := by
  unfold sector gram
  rw [integral_const_mul]
  congr 1
  exact integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin N ↦ stdGaussian)
    (fun i : Fin N ↦ fun z : ℝ ↦ hfun (ν (q i)) z*hfun (ν (p i)) z*f z)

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

theorem actual_mul_integrable {N : ℕ} {f : ℝ→ℝ} (ν : Fin N→ℕ) (hf:Admissible ν f):
    Integrable (fun x:cartan N↦weight ν x*∏i,f (x i)) (gaussianCartan N):=by
  simp_rw [expand ν]
  exact integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦sector_int ν hf p q))

theorem andreief {N : ℕ} {f : ℝ → ℝ} (ν : Fin N → ℕ) (hf : Admissible ν f) :
    (∫ x : cartan N, weight ν x*∏ i, f (x i) ∂gaussianCartan N)=N.factorial*(gram ν f).det := by
  simp_rw [expand ν]
  rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ sector_int ν hf p q))]
  simp_rw [integral_finsetSum _ (fun q _ ↦ sector_int ν hf _ q),sector_integral ν,row]
  simp [Fintype.card_perm]

theorem observable_det {N : ℕ} {f : ℝ → ℝ} (ν : Fin N → ℕ) (V:Function.Injective ν) (hf : Admissible ν f) :
    observable ν f=(compressed ν f).det := by
  have mat : gram ν f=Matrix.diagonal (fun i : Fin N ↦ ((ν i).factorial:ℝ))*compressed ν f := by
    ext i j;simp [Matrix.diagonal_mul,compressed];field_simp
  rw [observable,andreief ν hf,part_exact ν V,mat,Matrix.det_mul,Matrix.det_diagonal]
  change _ = _
  field_simp [(norms_positive ν).ne',Nat.factorial_ne_zero]
  simp [norms,mul_comm]

theorem admissible_exp {N : ℕ} (ν : Fin N → ℕ) (t : ℝ) : Admissible ν (fun z ↦ Real.exp (t*z)) := by
  intro i j
  simpa only [hfun,Polynomial.eval_mul] using integrable_gaussianPoly (hermiteR (ν i)*hermiteR (ν j)) t

theorem gram_exp {N : ℕ} (ν : Fin N → ℕ) (t : ℝ) (i j : Fin N) :
    gram ν (fun z ↦ Real.exp (t*z)) i j=hermiteGram (ν i) (ν j) t := by
  simp [gram,hermiteGram,gaussianPoly,hfun]

#print axioms andreief
#print axioms observable_det
end AdS5CFT4.Localization.OrientifoldAndreief
