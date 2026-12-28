import AdS5CFT4.Localization.WilsonMultiplicative
import AdS5CFT4.Localization.Center
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Antisymmetric Wilson characters at every finite rank
The coefficient in the fugacity is derived from the actual elementary
symmetric polynomial of exp(t x_i) measured in the Weyl integral. One
determinant evaluates all exterior powers. The final minors are Hermite
orbital integrals, not eigenvalues presumed independent. -/
open MeasureTheory ProbabilityTheory Finset Matrix Polynomial Real
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.ExteriorWilson
open WilsonMultiplicative

def charges {N : ℕ} (s : Finset (Fin N)) (t : ℝ) : cartan N := fun i ↦ if i∈s then t else 0

theorem product_source {N : ℕ} (s : Finset (Fin N)) (t : ℝ) (x : cartan N) :
    sourceWeight (charges s t) x=weylWeight x*∏ i∈s,exp (t*x i) := by
  unfold sourceWeight charges
  congr 1
  simp_rw [ite_mul,zero_mul,apply_ite exp,exp_zero]
  simp [Finset.prod_ite]

/-- Finite measured generating polynomial; the kth coefficient is the U(N)
exterior trace (not divided by dim Λᵏ). -/
def generating (N : ℕ) (t : ℝ) : ℝ[X] :=
  ∑ s : Finset (Fin N), Polynomial.C (sourceIntegral (charges s t)/partition N)*X^s.card

def extU (N k : ℕ) (t : ℝ) :=
  (∑ s∈(univ : Finset (Fin N)).powersetCard k,sourceIntegral (charges s t))/partition N

theorem generating_coeff (N k : ℕ) (t : ℝ) : (generating N t).coeff k=extU N k t := by
  simp only [generating,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,extU]
  rw [←Finset.sum_filter, Finset.sum_div]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext s;simp [Finset.mem_powersetCard,eq_comm]

theorem fugacity_measured (N : ℕ) (t y : ℝ) :
    (generating N t).eval y=observable N (fun z ↦ y*exp (t*z)+1) := by
  have expand (x : cartan N) :
      weylWeight x*(∏ i,(y*exp (t*x i)+1))=
        ∑ s : Finset (Fin N),y^s.card*sourceWeight (charges s t) x := by
    rw [Finset.prod_add_one (f:=fun i : Fin N ↦ y*exp (t*x i)) univ,show (univ : Finset (Fin N)).powerset=univ by ext s;simp,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro s _
    rw [product_source,Finset.prod_mul_distrib,Finset.prod_const] <;> ring
  simp only [observable,expand,integral_finsetSum _ (fun s _ ↦
    (integrable_sourceWeight (charges s t)).const_mul _),integral_const_mul,sourceIntegral,
    generating,Polynomial.eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,Finset.sum_div]
  apply Finset.sum_congr rfl;intro s _;ring

def occupied (N : ℕ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ := compressed N (fun z ↦ exp (t*z))

theorem occupied_apply (N : ℕ) (t : ℝ) (i j : Fin N) :
    occupied N t i j=hermiteGram i j t/(i.val.factorial:ℝ) := by rw [occupied,compressed,gram_exp]

private theorem test_integral (N : ℕ) (t y : ℝ) (i j : Fin N) :
    Integrable (fun z ↦ hfun i z*hfun j z*(y*exp (t*z)+1)) stdGaussian ∧
    gram N (fun z ↦ y*exp (t*z)+1) i j=y*hermiteGram i j t+hermiteGram i j 0 := by
  have he (z : ℝ) : hfun i z*hfun j z*(y*exp (t*z)+1)=
    y*(hfun i z*hfun j z*exp (t*z))+hfun i z*hfun j z*exp (0*z) := by simp;ring
  simp only [WilsonMultiplicative.gram,he]
  have ht := (admissible_exp N t i j).const_mul y
  have h0 := admissible_exp N 0 i j
  refine ⟨(ht.add h0),?_⟩
  rw [integral_add ht h0, integral_const_mul]
  rw [←gram_exp N t,←gram_exp N 0]
  rfl

theorem determinant_generating (N : ℕ) (t : ℝ) :
    generating N t=Matrix.det (1+(X:ℝ[X]) • (occupied N t).map C) := by
  apply Polynomial.funext
  intro y
  rw [fugacity_measured,observable_det (fun i j ↦ (test_integral N t y i j).1)]
  rw [←Polynomial.coe_evalRingHom,RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    RingHom.map_add,RingHom.map_mul,Polynomial.coe_evalRingHom,eval_X,eval_C,occupied,compressed,
    (test_integral N t y i j).2,gram_exp,hermiteGram_zero_source]
  by_cases h : i=j
  · subst j;simp [Matrix.one_apply,add_div,compressed,gram_exp];field_simp;ring
  · simp [Matrix.one_apply,h,Fin.val_ne_of_ne h,add_div,compressed,gram_exp] <;> ring

theorem finite_exterior_minors (N k : ℕ) (t : ℝ) :
    extU N k t = ∑ s∈(univ : Finset (Fin N)).powersetCard k,
      ((occupied N t).submatrix (Subtype.val : s → Fin N) Subtype.val).det := by
  rw [←generating_coeff,determinant_generating,Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

#print axioms finite_exterior_minors
end AdS5CFT4.Localization.ExteriorWilson
