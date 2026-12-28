import AdS5CFT4.Localization.GapBorelEvenPoly
/-! # Actual finite-rank gap degree bound
The highest equal pair of occupied Hermite levels cancels exactly
between the direct/exchange terms, even as multivariate polynomials.
Distinct levels are at most N−1 and N−2. The measured centre-coordinate
integration cannot increase the degree of the remaining gap coordinate.
-/
noncomputable section
open Real Finset Polynomial
namespace AdS5CFT4.Localization.GapBorel
open JointHermite WilsonMultiplicative
open MvPolynomial in
theorem HP_degree(i:ℕ)(v:P2)(H:v.totalDegree ≤ 1):
    (HP i v).totalDegree ≤ i:=by
  rw [HP,Polynomial.eval₂_eq_sum_range,hermiteR_natDegree]
  apply totalDegree_finsetSum_le
  intro j J
  have J' := mem_range.mp J
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_pow _ _).trans
  exact (Nat.mul_le_mul_left j H).trans (by omega)

open MvPolynomial in
theorem x_degree:xP.totalDegree ≤ 1:=by
  unfold xP
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  apply (totalDegree_add _ _).trans
  simp

open MvPolynomial in
theorem y_degree:yP.totalDegree ≤ 1:=by
  unfold yP
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  apply (totalDegree_sub _ _).trans
  simp

def kpTerm(i:ℕ)(v w:P2):P2:=HP i v*HP i w*MvPolynomial.C (1/(i.factorial:ℝ))

def block(N:ℕ)(a b:Fin N):P2:=
    kpTerm a xP xP*kpTerm b yP yP-kpTerm a xP yP*kpTerm b xP yP

theorem block_sum(N:ℕ):
    gapBivariate N=∑a:Fin N,∑b:Fin N,block N a b:=by
  unfold gapBivariate KP block kpTerm
  rw [pow_two]
  simp_rw [sum_mul,mul_sum,←sum_sub_distrib]

theorem block_diagonal(N:ℕ)(a:Fin N):block N a a=0:=by unfold block kpTerm;ring

open MvPolynomial in
theorem kpTerm_degree(i:ℕ)(v w:P2)(V:v.totalDegree ≤ 1)(W:w.totalDegree ≤ 1):
    (kpTerm i v w).totalDegree ≤ 2*i:=by
  unfold kpTerm
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact (totalDegree_mul _ _).trans (by have A:=HP_degree i v V;have B:=HP_degree i w W;omega)

open MvPolynomial in
theorem block_degree(N:ℕ)(a b:Fin N):
    (block N a b).totalDegree ≤ 2*(a.val+b.val):=by
  unfold block
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by
      have A:=kpTerm_degree a xP xP x_degree x_degree
      have B:=kpTerm_degree b yP yP y_degree y_degree
      omega)
  · exact (totalDegree_mul _ _).trans (by
      have A:=kpTerm_degree a xP yP x_degree y_degree
      have B:=kpTerm_degree b xP yP x_degree y_degree
      omega)

open MvPolynomial in
theorem bivariate_degree{N:ℕ}(H:2 ≤ N):
    (gapBivariate N).totalDegree ≤ 4*N-6:=by
  rw [block_sum]
  apply totalDegree_finsetSum_le
  intro a _
  apply totalDegree_finsetSum_le
  intro b _
  by_cases E:a=b
  · subst b;rw [block_diagonal,totalDegree_zero];omega
  · have A:=a.isLt
    have B:=b.isLt
    have D:a.val≠b.val:=fun P↦E (Fin.ext P)
    exact (block_degree N a b).trans (by omega)

theorem momentLower_degree(p:P2):(momentLower p).natDegree ≤ p.totalDegree:=by
  unfold momentLower
  apply natDegree_sum_le_of_forall_le
  intro d Dd
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact (MvPolynomial.le_degreeOf_of_mem_support 0 Dd).trans (MvPolynomial.degreeOf_le_totalDegree p 0)

theorem gap_degree{N:ℕ}(H:2 ≤ N):
    (gapPolynomial N).natDegree ≤ 4*N-6:=
  (momentLower_degree _).trans (bivariate_degree H)
#print axioms gap_degree
end AdS5CFT4.Localization.GapBorel
