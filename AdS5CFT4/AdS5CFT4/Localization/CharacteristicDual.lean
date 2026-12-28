import AdS5CFT4.Localization.CharacteristicBordered
/-! Exact finite-N Hermitian Gaussian multi-probe characteristic
polynomial average. Orthogonality makes the true bordered Gaussian
matrix block lower triangular, leaving only the determinant on the
requested external source labels. All finite orientations and
constant factors are fixed by the original Weyl partition. -/
noncomputable section
open Matrix Polynomial Finset MeasureTheory
open scoped Matrix
namespace AdS5CFT4.Localization.Characteristic
open WilsonMultiplicative
def shiftedHermite (N:ℕ){M:ℕ}(z:cartan M):Matrix (Fin M) (Fin M) ℝ:=
  fun i j↦hfun (N+j.val) (z i)
lemma orthogonal_border(N:ℕ){M:ℕ}(z:cartan M):
    border (N:=N) 1 z =
      Matrix.fromBlocks
        (Matrix.diagonal (fun i:Fin N↦(i.val.factorial:ℝ))) 0
        (Matrix.of (fun i:Fin M↦fun j:Fin N↦hfun j.val (z i)))
        (shiftedHermite N z):=by
  ext i j
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      simp [border,orbDegree,moment_exact,Matrix.diagonal_apply,Fin.val_inj]
    | inr j=>
      have E:i.val≠N+j.val:=by omega
      simp [border,orbDegree,moment_exact,E]
  | inr i=>cases j <;> rfl
lemma border_det (N:ℕ){M:ℕ}(z:cartan M):
    (border (N:=N) 1 z).det=normProduct N*(shiftedHermite N z).det:=by
  rw [orthogonal_border,Matrix.det_fromBlocks_zero₁₂,Matrix.det_diagonal]
  rfl
def normalizedChar (N:ℕ){M:ℕ}(z:cartan M):ℝ:=
  (∫x:cartan N,weylWeight x*doubleInsertion x z ∂gaussianCartan N)/partition N
lemma actual_source_product{N M:ℕ}(x:cartan N)(z:cartan M):
    doubleInsertion x z=∏i:Fin N,∏j:Fin M,(z j-x i):=by
  unfold doubleInsertion
  simp_rw [char_value]
  exact prod_comm
/-- No division by a colliding-source Vandermonde: the homogeneous
identity holds even at equal source labels. -/
theorem measured_homogeneous (N:ℕ){M:ℕ}(z:cartan M):
    (Matrix.vandermonde z).det*normalizedChar N z=(shiftedHermite N z).det:=by
  have E(x:cartan N):(Matrix.vandermonde z).det*(weylWeight x*doubleInsertion x z)=
      (Matrix.vandermonde x).det*(evalBlock (hermiteBasis N M) x z).det:=by
    rw [exact_cross_factor,weylWeight]
    ring
  have J:=actual_border_integral (N:=N) z
  have V:((Matrix.vandermonde z).det*(∫x:cartan N,weylWeight x*doubleInsertion x z ∂gaussianCartan N))=
      partition N*(shiftedHermite N z).det:=by
    rw [←integral_const_mul]
    simp_rw [E]
    rw [J,border_det,partition_exact]
    ring
  unfold normalizedChar
  have P:partition N≠0:=(partition_pos N).ne'
  rw [←mul_div_assoc,V,mul_div_cancel_left₀ _ P]
/-- Actual all-rank and all-number-of-distinct-probe formula. -/
theorem measured_distinct (N:ℕ){M:ℕ}(z:cartan M)(Z:Function.Injective z):
    normalizedChar N z=(shiftedHermite N z).det/(Matrix.vandermonde z).det:=by
  have D: (Matrix.vandermonde z).det≠0:=Matrix.det_vandermonde_ne_zero_iff.mpr Z
  apply (eq_div_iff D).2
  rw [mul_comm,measured_homogeneous]
#print axioms measured_homogeneous
#print axioms measured_distinct
end AdS5CFT4.Localization.Characteristic
