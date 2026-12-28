import AdS5CFT4.Localization.ChiralSlater
/-! Multi-probe Hermitian characteristic polynomial, actual finite-rank
Weyl measure. The extended alternant factors exactly including source
collisions. Rather than compare a large product over ordered pairs,
use a second monic polynomial basis whose upper-right block vanishes
because its columns contain the actual characteristic polynomial. -/
noncomputable section
open Polynomial Matrix Finset
open scoped Matrix
namespace AdS5CFT4.Localization.Characteristic
open WilsonMultiplicative ChiralSlater
def charPoly {N:ℕ}(x:cartan N):ℝ[X]:=∏i,(X-C (x i))
lemma char_monic {N:ℕ}(x:cartan N):(charPoly x).Monic:=
  Polynomial.monic_prod_X_sub_C x univ
lemma char_degree {N:ℕ}(x:cartan N):(charPoly x).natDegree=N:=by
  unfold charPoly
  rw [natDegree_prod_of_monic _ _ (fun i _↦monic_X_sub_C (x i))]
  simp
lemma char_value {N:ℕ}(x:cartan N)(z:ℝ):(charPoly x).eval z=∏i,(z-x i):=by
  simp [charPoly,Polynomial.eval_prod]
lemma char_at_root {N:ℕ}(x:cartan N)(i:Fin N):(charPoly x).eval (x i)=0:=by
  rw [char_value]
  exact prod_eq_zero (mem_univ i) (sub_self _)
abbrev ColorPair(N M:ℕ):=Fin N ⊕ Fin M
def orbDegree {N M:ℕ}:ColorPair N M→ℕ:=Sum.elim Fin.val (fun j↦N+j.val)
def sourcePoint {N M:ℕ}(x:cartan N)(z:cartan M):ColorPair N M→ℝ:=Sum.elim x z
def evalBlock{N M:ℕ}(p:ColorPair N M→ℝ[X])(x:cartan N)(z:cartan M):
    Matrix (ColorPair N M) (ColorPair N M) ℝ:=fun i j↦(p j).eval (sourcePoint x z i)
def hermiteBasis(N M:ℕ):ColorPair N M→ℝ[X]:=fun i↦hermiteR (orbDegree i)
def rootBasis{N M:ℕ}(x:cartan N):ColorPair N M→ℝ[X]:=
  Sum.elim (fun j↦hermiteR j.val) (fun j↦charPoly x*hermiteR j.val)
lemma same_alternant {N M:ℕ}(p:ColorPair N M→ℝ[X])(x:cartan N)(z:cartan M)
    (A:∀i,(p i).natDegree=orbDegree i)(B:∀i,(p i).Monic):
    (evalBlock p x z).det=(Matrix.vandermonde (Fin.append x z)).det:=by
  let e:ColorPair N M ≃ Fin (N+M):=finSumFinEquiv
  let q:Fin (N+M)→ℝ[X]:=p ∘ e.symm
  have E(i:ColorPair N M):(e i).val=orbDegree i:=by cases i <;> rfl
  have D(i:Fin (N+M)):(q i).natDegree=i.val:=by
    unfold q;rw [Function.comp_apply,A,←E,e.apply_symm_apply]
  have C:(evalBlock p x z)=(Matrix.of (fun i j:Fin (N+M)↦(q j).eval (Fin.append x z i))).submatrix e e:=by
    ext i j
    change (p j).eval (sourcePoint x z i)=(p (e.symm (e j))).eval (Fin.append x z (e i))
    rw [e.symm_apply_apply]
    cases i <;> simp [e,sourcePoint,Fin.append_left,Fin.append_right]
  rw [C,Matrix.det_submatrix_equiv_self]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (Fin.append x z) q D (fun i↦B _)).symm
lemma hermite_alternant {N M:ℕ}(x:cartan N)(z:cartan M):
    (evalBlock (hermiteBasis N M) x z).det=(Matrix.vandermonde (Fin.append x z)).det:=
  same_alternant _ _ _ (fun i↦hermiteR_natDegree _) (fun i↦hermiteR_monic _)
lemma root_alternant {N M:ℕ}(x:cartan N)(z:cartan M):
    (evalBlock (rootBasis (M:=M) x) x z).det=(Matrix.vandermonde (Fin.append x z)).det:=by
  apply same_alternant
  · intro i;cases i with
    | inl j=>exact hermiteR_natDegree _
    | inr j=>
      change (charPoly x*hermiteR j.val).natDegree=N+j.val
      rw [natDegree_mul (char_monic x).ne_zero (hermiteR_monic j.val).ne_zero,char_degree,hermiteR_natDegree]
  · intro i;cases i with
    | inl j=>exact hermiteR_monic _
    | inr j=>exact (char_monic x).mul (hermiteR_monic _)
def doubleInsertion{N M:ℕ}(x:cartan N)(z:cartan M):ℝ:=∏i, (charPoly x).eval (z i)
lemma root_block {N M:ℕ}(x:cartan N)(z:cartan M):
    evalBlock (rootBasis (M:=M) x) x z =
      Matrix.fromBlocks
        (Matrix.of (fun i j:Fin N↦hfun j.val (x i))) 0
        (Matrix.of (fun i:Fin M↦fun j:Fin N↦hfun j.val (z i)))
        (Matrix.diagonal (fun i:Fin M↦(charPoly x).eval (z i))*
          Matrix.of (fun i j:Fin M↦hfun j.val (z i))) :=by
  ext i j
  cases i <;> cases j <;>
    simp [evalBlock,rootBasis,sourcePoint,hfun,Matrix.diagonal_mul,Polynomial.eval_mul,char_at_root]
theorem exact_cross_factor {N M:ℕ}(x:cartan N)(z:cartan M):
    (evalBlock (hermiteBasis N M) x z).det=
      (Matrix.vandermonde x).det*(Matrix.vandermonde z).det*doubleInsertion x z:=by
  rw [hermite_alternant,←root_alternant,root_block,Matrix.det_fromBlocks_zero₁₂,Matrix.det_mul,Matrix.det_diagonal]
  have X:(Matrix.of (fun i j:Fin N↦hfun j.val (x i))).det=(Matrix.vandermonde x).det:=vacuum x
  have Z:(Matrix.of (fun i j:Fin M↦hfun j.val (z i))).det=(Matrix.vandermonde z).det:=vacuum z
  rw [X,Z]
  unfold doubleInsertion
  ring
#print axioms exact_cross_factor
end AdS5CFT4.Localization.Characteristic
