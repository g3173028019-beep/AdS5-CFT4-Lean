import AdS5CFT4.Localization.SchurGasInfinite
/-! # Rank one and two actual Schur gas spectra
Finite-color canonical determinant reduces to Z₁=Trρ and
Z₂=((Trρ)²−Trρ²)/2, derived from the actual fully convergent
occupation sum and genuine repeated-mode subtraction.
-/
noncomputable section
open Finset Filter Complex
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def secondTrace(r:ℝ):ℝ:=∑'p:ℤ,(lambda r p)^2
theorem lambda_le_one{r:ℝ}(R:0<r)(R1:r<1)(p:ℤ):lambda r p≤1:=
  (weight_bound R p).trans (pow_le_one₀ R.le R1.le)
theorem squares_summable{r:ℝ}(R:0<r)(R1:r<1):Summable (fun p:ℤ↦(lambda r p)^2):=
  Summable.of_nonneg_of_le (fun p↦sq_nonneg _) (fun p↦by nlinarith [mul_nonneg ((positive R p).le) (sub_nonneg.mpr (lambda_le_one R R1 p))]) (weight_summable R R1)

theorem rankOne(r:ℝ):spectralCanonical 1 r=total r:=by
  unfold spectralCanonical total
  have E:∀a:Fin 1→ℤ,occupation r a=lambda r (a 0):=by
    intro a
    have A:Function.Injective a:=fun _ _ _↦Subsingleton.elim _ _
    simp [occupation,A,productWeight,Fin.prod_univ_one]
  simp_rw [E]
  have H: (∑'a:Fin 1→ℤ,lambda r (a 0))=∑'p:ℤ,lambda r p:=
    (Equiv.funUnique (Fin 1) ℤ).tsum_eq _
  rw [H];norm_num
theorem pair_inj_iff(a:Fin 2→ℤ):Function.Injective a↔a 0≠a 1:=by
  constructor
  · intro H E;have J:=H E;norm_num at J
  · intro H i j E
    fin_cases i <;>fin_cases j <;>simp_all

def pairProduct(r:ℝ)(p:ℤ×ℤ):ℝ:=lambda r p.1*lambda r p.2
def pairDiag(r:ℝ)(p:ℤ×ℤ):ℝ:=if p.1=p.2 then (lambda r p.1)^2 else 0
theorem pairProduct_sum{r:ℝ}(R:0<r)(R1:r<1):
    Summable (pairProduct r):=
  (weight_summable R R1).mul_of_nonneg (weight_summable R R1) (fun p↦(positive R p).le) (fun p↦(positive R p).le)
theorem pairDiag_sum{r:ℝ}(R:0<r)(R1:r<1):
    Summable (pairDiag r):=by
  refine Summable.of_nonneg_of_le ?_ ?_ (pairProduct_sum R R1)
  · intro p;unfold pairDiag;split_ifs <;> positivity
  · intro p;unfold pairProduct pairDiag
    split_ifs with E
    · rw [E,pow_two]
    · exact mul_nonneg (positive R p.1).le (positive R p.2).le
theorem pairDiag_integral{r:ℝ}(R:0<r)(R1:r<1):
    (∑'p:ℤ×ℤ,pairDiag r p)=secondTrace r:=by
  rw [(pairDiag_sum R R1).tsum_prod]
  have E:∀p:ℤ,(∑'k:ℤ,pairDiag r (p,k))=(lambda r p)^2:=by
    intro p;unfold pairDiag
    simp_rw [eq_comm]
    rw [tsum_eq_single p]
    · simp
    · intro b B;simp [B,Ne.symm B]
  simp_rw [E];rfl
theorem rankTwo{r:ℝ}(R:0<r)(R1:r<1):
    spectralCanonical 2 r=((total r)^2-secondTrace r)/2:=by
  unfold spectralCanonical
  rw [←(finTwoArrowEquiv ℤ).symm.tsum_eq]
  have E:∀p:ℤ×ℤ,occupation r ((finTwoArrowEquiv ℤ).symm p)=pairProduct r p-pairDiag r p:=by
    intro p
    have A:=pair_inj_iff ((finTwoArrowEquiv ℤ).symm p)
    simp only [finTwoArrowEquiv_symm_apply,Fin.cons_zero,Fin.cons_succ,Fin.cons_zero] at A
    unfold occupation productWeight pairProduct pairDiag
    rw [Fin.prod_univ_two]
    by_cases H:p.1=p.2
    · have J:¬Function.Injective ((finTwoArrowEquiv ℤ).symm p):=fun I↦(A.mp I) H
      simp [H,J,finTwoArrowEquiv_symm_apply,pow_two]
    · have J:=A.mpr H
      simp [H,J,finTwoArrowEquiv_symm_apply]
  simp_rw [E]
  rw [Summable.tsum_sub (pairProduct_sum R R1) (pairDiag_sum R R1),pairDiag_integral R R1]
  have G:((∑'p:ℤ,lambda r p)*∑'p:ℤ,lambda r p)=∑'p:ℤ×ℤ,pairProduct r p:=
    (weight_summable R R1).tsum_mul_tsum (weight_summable R R1) (pairProduct_sum R R1)
  rw [←G,←pow_two,total]
  norm_num [Nat.factorial]
theorem actual_rankTwo{r:ℝ}(R:0<r)(R1:r<1):
    canonical 2 r=(((total r)^2-secondTrace r)/2:ℝ):=by
  rw [actual_canonical 2 R R1,rankTwo R R1]
#print axioms rankOne
#print axioms rankTwo
#print axioms actual_rankTwo
end AdS5CFT4.Localization.SchurGas
