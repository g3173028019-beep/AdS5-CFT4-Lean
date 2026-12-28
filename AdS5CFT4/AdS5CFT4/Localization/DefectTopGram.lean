import AdS5CFT4.Localization.DefectTopFunctional
import Mathlib.LinearAlgebra.Matrix.PosDef
/-! # Actual all-degree monic orthogonal primaries of a positive readout
The full lower moment matrix is genuinely positive definite, not an
assumed inverse. The monic primary subtracts its measured overlaps,
and uniqueness follows from positivity on the actual polynomial
difference. The machinery is valid for both endpoint scales. -/
open Polynomial Finset Matrix
open scoped Matrix
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional

abbrev Functional:=ℝ[X] →ₗ[ℝ] ℝ
def Positive(F:Functional):Prop:=∀p:ℝ[X],p≠0→0<F (p^2)
def lowPoly{n:ℕ}(v:Fin n→ℝ):ℝ[X]:=∑i:Fin n,v i•X^i.val

theorem low_coeff{n:ℕ}(v:Fin n→ℝ)(i:Fin n):(lowPoly v).coeff i.val=v i:=by
  unfold lowPoly
  rw [finsetSum_coeff,sum_eq_single i]
  · simp only [Polynomial.smul_eq_C_mul,coeff_C_mul,coeff_X_pow_self,mul_one]
  · intro j _ J
    have K:i.val≠j.val:=fun H↦J (Fin.ext H).symm
    simp [Polynomial.smul_eq_C_mul,coeff_C_mul,coeff_X_pow,K]
  · simp
theorem low_coeff_high{n:ℕ}(v:Fin n→ℝ){k:ℕ}(K:n≤k):(lowPoly v).coeff k=0:=by
  unfold lowPoly
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  simp [Polynomial.smul_eq_C_mul,coeff_C_mul,coeff_X_pow,show k≠i.val by omega]
theorem low_ne_zero{n:ℕ}{v:Fin n→ℝ}(V:v≠0):lowPoly v≠0:=by
  intro E;apply V;funext i
  rw [←low_coeff v i,E,coeff_zero];rfl

def gram(F:Functional)(n:ℕ):Matrix (Fin n) (Fin n) ℝ:=
  fun i j↦F (X^(i.val+j.val))
def cross(F:Functional)(n:ℕ):Fin n→ℝ:=fun i↦F (X^(i.val+n))

theorem gram_pos(F:Functional)(P:Positive F)(n:ℕ):(gram F n).PosDef:=by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [gram,Matrix.conjTranspose_apply,add_comm]
  · intro v V
    have H:F ((lowPoly v)^2)=star v ⬝ᵥ (gram F n *ᵥ v):=by
      unfold lowPoly
      rw [pow_two,sum_mul]
      simp_rw [mul_sum]
      simp only [smul_mul_assoc,mul_smul_comm,←pow_add,map_sum,map_smul,smul_eq_mul,RingHom.id_apply]
      simp only [Matrix.mulVec_apply_eq_sum,dotProduct,gram,Pi.star_apply,star_trivial,Finset.mul_sum]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      ring
    rw [←H]
    exact P _ (low_ne_zero V)

theorem gram_det_ne(F:Functional)(P:Positive F)(n:ℕ):(gram F n).det≠0:=(gram_pos F P n).det_pos.ne'

def coefficients(F:Functional)(n:ℕ):Fin n→ℝ:=(gram F n)⁻¹ *ᵥ cross F n
def primary(F:Functional)(n:ℕ):ℝ[X]:=X^n-lowPoly (coefficients F n)

theorem coeff_solve(F:Functional)(P:Positive F)(n:ℕ):
    gram F n *ᵥ coefficients F n=cross F n:=by
  unfold coefficients
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (gram_det_ne F P n)),Matrix.one_mulVec]

theorem primary_top(F:Functional)(n:ℕ):(primary F n).coeff n=1:=by
  rw [primary,coeff_sub,coeff_X_pow_self,low_coeff_high _ (le_rfl),sub_zero]
theorem primary_high(F:Functional)(n k:ℕ)(H:n<k):(primary F n).coeff k=0:=by
  rw [primary,coeff_sub,coeff_X_pow,if_neg (by omega),low_coeff_high _ H.le,sub_zero]
theorem primary_degree(F:Functional)(n:ℕ):(primary F n).natDegree=n:=by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k K↦primary_high F n k K)
  · apply le_natDegree_of_ne_zero
    rw [primary_top];norm_num
theorem primary_ne(F:Functional)(n:ℕ):primary F n≠0:=by
  intro E
  have J:=primary_top F n
  rw [E,coeff_zero] at J
  norm_num at J

theorem primary_lower(F:Functional)(P:Positive F)(n:ℕ)(i:Fin n):
    F (X^i.val*primary F n)=0:=by
  unfold primary lowPoly
  rw [mul_sub,map_sub,mul_sum,map_sum]
  simp_rw [mul_smul_comm,map_smul,smul_eq_mul,←pow_add]
  have H:=congrFun (coeff_solve F P n) i
  rw [Matrix.mulVec_apply_eq_sum] at H
  unfold gram cross at H
  simp_rw [mul_comm (coefficients F n _)]
  rw [H,sub_self]

theorem orthogonal_to_lower(F:Functional)(P:Positive F)(n:ℕ){p:ℝ[X]}(H:p.natDegree<n):
    F (p*primary F n)=0:=by
  have E:p=∑i:Fin n,C (p.coeff i.val)*X^i.val:=by
    rw [Fin.sum_univ_eq_sum_range (fun k:ℕ↦C (p.coeff k)*X^k) n]
    exact p.as_sum_range_C_mul_X_pow' H
  rw [E,sum_mul,map_sum]
  simp_rw [←Polynomial.smul_eq_C_mul,smul_mul_assoc,map_smul,primary_lower F P n,smul_zero,sum_const_zero]

theorem unique_primary(F:Functional)(P:Positive F)(n:ℕ)(q:ℝ[X])
    (T:q.coeff n=1)(B:∀k,n<k→q.coeff k=0)(O:∀i:Fin n,F (X^i.val*q)=0):
    q=primary F n:=by
  let r : ℝ[X]:=q-primary F n
  have R : ∀ k : ℕ, n ≤ k → r.coeff k = 0 := by
    intro k K
    by_cases H:k=n
    · subst k;simp [r,T,primary_top]
    · simp [r,B k (by omega),primary_high F n k (by omega)]
  by_contra J
  have V:r≠0:=sub_ne_zero.mpr J
  have L:r.natDegree<n:=by
    by_contra! C
    exact (leadingCoeff_ne_zero.mpr V) (by simpa only [coeff_natDegree] using R _ C)
  have A:F (r*q)=0:=by
    have E:r=∑i:Fin n,C (r.coeff i.val)*X^i.val:=by
      rw [Fin.sum_univ_eq_sum_range (fun k:ℕ↦C (r.coeff k)*X^k) n]
      exact r.as_sum_range_C_mul_X_pow' L
    rw [E,sum_mul,map_sum]
    simp_rw [←Polynomial.smul_eq_C_mul,smul_mul_assoc,map_smul,O,smul_zero,sum_const_zero]
  have C:=orthogonal_to_lower F P n L
  have D:=P r V
  rw [pow_two,show r*r=r*q-r*primary F n by unfold r;ring,map_sub,A,C,sub_zero] at D
  exact lt_irrefl _ D

def norm(F:Functional)(n:ℕ):ℝ:=F ((primary F n)^2)
theorem norm_pos(F:Functional)(P:Positive F)(n:ℕ):0<norm F n:=P _ (primary_ne F n)
def three(F:Functional)(p q r:ℕ):ℝ:=
  F (primary F p*primary F q*primary F r)/Real.sqrt (norm F p*norm F q*norm F r)

#print axioms gram_pos
#print axioms unique_primary
#print axioms norm_pos
end AdS5CFT4.Localization.DefectTopFunctional
