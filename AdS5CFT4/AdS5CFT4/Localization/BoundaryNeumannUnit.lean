import AdS5CFT4.Localization.MatrixIntegral
/-! # Neumann hemisphere real exponential alternant
The independent real Gaussian integral in the pure U(N) N=4 Neumann
hemisphere (arXiv:2010.14520, (5.23)).  This is not the double-sided
T[SU(N)] imaginary Fourier transform: here every source is real, each
summand is absolutely integrable, and a single power of the rational
Weyl determinant is paired with the hyperbolic one. -/
open MeasureTheory Polynomial Matrix Finset Real
noncomputable section
namespace AdS5CFT4.Localization.BoundaryNeumann
abbrev Perm (n:ℕ):=Equiv.Perm (Fin n)
def unitDensity {n:ℕ}(h x:cartan n):ℝ:=
  (Matrix.vandermonde x).det*Real.exp (∑ i,h i*x i)
def alternant {n:ℕ}(h x:cartan n):ℝ:=
  (Matrix.of (fun i j:Fin n↦Real.exp (h j*x i))).det
def unitPair {n:ℕ}(h x:cartan n):ℝ:=(Matrix.vandermonde x).det*alternant h x
def halfsq {n:ℕ}(h:cartan n):ℝ:=∑ i,(h i)^2/2
theorem detHermite {n:ℕ}(x:cartan n):
    (Matrix.vandermonde x).det=∑ p:Perm n,eps p*∏ i,(hermiteR (p i)).eval (x i):=by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j:Fin n↦hermiteR j.val) (fun j↦hermiteR_natDegree j.val)
    (fun j↦hermiteR_monic j.val),←Matrix.det_transpose,Matrix.det_apply']
  rfl
theorem unitExpand {n:ℕ}(h x:cartan n):
    unitDensity h x=∑ p:Perm n,eps p*∏ i,(hermiteR (p i)).eval (x i)*Real.exp (h i*x i):=by
  unfold unitDensity
  rw [detHermite,Real.exp_sum,Finset.sum_mul]
  apply sum_congr rfl;intro p _
  rw [Finset.prod_mul_distrib];ring
theorem termI {n:ℕ}(h:cartan n)(p:Perm n):
    Integrable (fun x:cartan n↦eps p*∏ i,(hermiteR (p i)).eval (x i)*Real.exp (h i*x i)) (gaussianCartan n):=by
  apply Integrable.const_mul
  apply Integrable.fintype_prod (f:=fun i:Fin n↦fun z:ℝ↦(hermiteR (p i)).eval z*Real.exp (h i*z))
  intro i;exact integrable_gaussianPoly (hermiteR (p i)) (h i)
theorem unitI {n:ℕ}(h:cartan n):Integrable (unitDensity h) (gaussianCartan n):=by
  simp_rw [show unitDensity h=fun x↦_ from funext (unitExpand h)]
  exact integrable_finsetSum _ (fun p _↦termI h p)
theorem single {m:ℕ}(h:ℝ):
    (∫ z:ℝ,(hermiteR m).eval z*Real.exp (h*z) ∂stdGaussian)=h^m*Real.exp (h^2/2):=by
  simpa only [hermiteGram,hermiteR_zero,mul_one,gaussianPoly] using hermiteGram_zero_right m h
theorem unit_exact {n:ℕ}(h:cartan n):
    (∫ x,unitDensity h x ∂gaussianCartan n)=Real.exp (halfsq h)*(Matrix.vandermonde h).det:=by
  simp_rw [unitExpand h]
  rw [integral_finsetSum _ (fun p _↦termI h p),←Matrix.det_transpose,Matrix.det_apply',Finset.mul_sum]
  apply sum_congr rfl;intro p _
  rw [integral_const_mul,integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin n↦stdGaussian)
    (fun i↦fun z:ℝ↦(hermiteR (p i)).eval z*Real.exp (h i*z))]
  simp_rw [single,Finset.prod_mul_distrib,←Real.exp_sum]
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply]
  unfold halfsq
  ring
theorem altExpand {n:ℕ}(h x:cartan n):
    alternant h x=∑ p:Perm n,eps p*Real.exp (∑ i,h (p i)*x i):=by
  unfold alternant;rw [←Matrix.det_transpose,Matrix.det_apply']
  apply sum_congr rfl;intro p _
  simp only [Matrix.transpose_apply,Matrix.of_apply,←Real.exp_sum]
theorem pairExpand {n:ℕ}(h x:cartan n):
    unitPair h x=∑ p:Perm n,eps p*unitDensity (h∘p) x:=by
  unfold unitPair;rw [altExpand,Finset.mul_sum]
  apply sum_congr rfl;intro p _;unfold unitDensity;simp only [Function.comp_apply];ring
theorem pairI {n:ℕ}(h:cartan n):Integrable (unitPair h) (gaussianCartan n):=by
  simp_rw [show unitPair h=fun x↦_ from funext (pairExpand h)]
  exact integrable_finsetSum _ (fun (p:Perm n) _↦(unitI (h∘p)).const_mul (eps p))
theorem vandPerm {n:ℕ}(h:cartan n)(p:Perm n):
   (Matrix.vandermonde (h∘p)).det=eps p*(Matrix.vandermonde h).det:=by
  have M:Matrix.vandermonde (h∘p)=(Matrix.vandermonde h).submatrix p id:=by
    ext i j; simp [Matrix.vandermonde_apply,Matrix.submatrix_apply]
  rw [M,Matrix.det_permute]
theorem pair_exact {n:ℕ}(h:cartan n):
    (∫ x,unitPair h x ∂gaussianCartan n)=(n.factorial:ℝ)*Real.exp (halfsq h)*(Matrix.vandermonde h).det:=by
  simp_rw [pairExpand h]
  rw [integral_finsetSum _ (fun (p:Perm n) _↦(unitI (h∘p)).const_mul (eps p))]
  have HP(p:Perm n):halfsq (h∘p)=halfsq h:=Equiv.sum_comp p (fun i↦(h i)^2/2)
  have E(p:Perm n):eps p*eps p=1:=by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit
  simp_rw [integral_const_mul,unit_exact,HP,vandPerm]
  have T(p:Perm n):eps p*(Real.exp (halfsq h)*(eps p*(Matrix.vandermonde h).det))=
      Real.exp (halfsq h)*(Matrix.vandermonde h).det:=by
    calc
      _=(eps p*eps p)*(Real.exp (halfsq h)*(Matrix.vandermonde h).det):=by ring
      _=_:=by rw [E,one_mul]
  simp_rw [T,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  ring
#print axioms pairI
#print axioms pair_exact
end AdS5CFT4.Localization.BoundaryNeumann
