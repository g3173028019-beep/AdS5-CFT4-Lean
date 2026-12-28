import AdS5CFT4.Localization.TensorTorusHodge4
/-! # Actual 6d mixed three-form Gram and wedge signs on M4 × T²
The mixed basis is the literal ordered 6-coordinate exterior word
e^p0∧e^p1∧e^(4+i). Coordinate torus periods are both one. The area A
and torus complex structure x+iy enter the metric only through the
inverse Gram; the oriented exterior wedge is independent of metric. -/
open Real Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus
abbrev Mixed:=F2×F2

def torusMetric(x y A:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![A/y,A*x/y;A*x/y,A*(x^2+y^2)/y]
def torusInv(x y A:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![(x^2+y^2)/(A*y),-x/(A*y);-x/(A*y),1/(A*y)]
theorem torus_det(x y A:ℝ)(Y:0<y):(torusMetric x y A).det=A^2:=by
  rw [Matrix.det_fin_two];simp [torusMetric];field_simp [Y.ne'];ring
theorem torus_inv(x y A:ℝ)(Y:0<y)(P:0<A):torusMetric x y A*torusInv x y A=1:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [torusMetric,torusInv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    field_simp [Y.ne',P.ne'] <;>ring
def ambientInv(x y A:ℝ):Matrix (Fin 4⊕Fin 2) (Fin 4⊕Fin 2) ℝ:=
  Matrix.fromBlocks etaInv 0 0 (torusInv x y A)
def mixedBasis(p:Fin 6)(i:Fin 2):Fin 3→Fin 6:=
  ![Fin.castAdd 2 (pairBasis p 0),Fin.castAdd 2 (pairBasis p 1),Fin.natAdd 4 i]
def mixedIndex(p:Fin 6)(i:Fin 2):Fin 3→(Fin 4⊕Fin 2):=
  ![Sum.inl (pairBasis p 0),Sum.inl (pairBasis p 1),Sum.inr i]
/-- True volume coefficient of wedge of the two 3-form coordinate basis
words, in the 6d orientation (0,1,2,3,u,v). -/
def mixedSign(p q:Fin 6)(i j:Fin 2):ℤ:=wordSign (Fin.append (mixedBasis p i) (mixedBasis q j))
def torusSign(i j:Fin 2):ℤ:=(![![0,1],![-1,0]]:Fin 2→Fin 2→ℤ) i j
set_option maxHeartbeats 1000000 in
theorem actual_mixed_sign:∀p q i j,mixedSign p q i j=pairSign p q*torusSign i j:=by decide
/-- The actual induced metric Gram element is the original 3x3 inverse
metric determinant on the wedge basis, not a fitted 2x2 matrix. -/
def mixedGram(x y A:ℝ)(p q:Fin 6)(i j:Fin 2):ℝ:=
  ((ambientInv x y A).submatrix (mixedIndex p i) (mixedIndex q j)).det
theorem actual_mixed_gram(x y A:ℝ)(p q:Fin 6)(i j:Fin 2):
    mixedGram x y A p q i j=pairGram p q*torusInv x y A i j:=by
  rw [mixedGram,Matrix.det_fin_three,pairGram,Matrix.det_fin_two]
  simp [ambientInv,mixedIndex,Matrix.submatrix_apply]
  try ring
def coeff(H:Mixed)(i:Fin 2):F2:=![H.1,H.2] i
def wedgeMixed(H K:Mixed):ℝ:=wedge4 H.1 K.2-wedge4 H.2 K.1
def innerMixed(x y A:ℝ)(H K:Mixed):ℝ:=
  A*(torusInv x y A 0 0*dot4 H.1 K.1+
    torusInv x y A 0 1*dot4 H.1 K.2+
    torusInv x y A 1 0*dot4 H.2 K.1+
    torusInv x y A 1 1*dot4 H.2 K.2)
theorem wedgeMixed_actual(H K:Mixed):
    (∑i:Fin 2,∑j:Fin 2,∑p:Fin 6,∑q:Fin 6,(mixedSign p q i j:ℝ)*coeff H i p*coeff K j q)=wedgeMixed H K:=by
  simp only [actual_mixed_sign,Int.cast_mul,Fin.sum_univ_two,torusSign,coeff]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons]
  simp [torusSign,wedge4_actual,wedgeMixed,sub_eq_add_neg]
theorem innerMixed_actual(x y A:ℝ)(H K:Mixed):
    A*(∑i:Fin 2,∑j:Fin 2,∑p:Fin 6,∑q:Fin 6,mixedGram x y A p q i j*coeff H i p*coeff K j q)=
       innerMixed x y A H K:=by
  simp only [actual_mixed_gram]
  have E(i j:Fin 2):(∑p:Fin 6,∑q:Fin 6,pairGram p q*torusInv x y A i j*coeff H i p*coeff K j q)=
      torusInv x y A i j*dot4 (coeff H i) (coeff K j):=by
    rw [←dot4_actual,mul_sum]
    apply sum_congr rfl;intro p _
    rw [mul_sum]
    apply sum_congr rfl;intro q _;ring
  simp_rw [E]
  simp only [innerMixed,coeff,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring
def starMixed(x y:ℝ)(H:Mixed):Mixed:=
  ((x/y)•star4 H.1-(1/y)•star4 H.2,
    ((x^2+y^2)/y)•star4 H.1-(x/y)•star4 H.2)
theorem starMixed_hodge(x y A:ℝ)(Y:0<y)(P:0<A)(H K:Mixed):
    wedgeMixed H (starMixed x y K)=innerMixed x y A H K:=by
  unfold wedgeMixed innerMixed starMixed
  simp [wedge4,dot4,star4,torusInv,Pi.smul_apply,Pi.sub_apply]
  field_simp [Y.ne',P.ne'];ring
theorem wedgeMixed_nondegenerate(K:Mixed)(H:∀F,wedgeMixed F K=0):K=(0,0):=by
  apply Prod.ext
  · apply wedge4_nondegenerate
    intro F
    have E:=H (0,F)
    simp [wedgeMixed,wedge4] at E
    unfold wedge4
    linarith only [E]
  · apply wedge4_nondegenerate
    intro F
    have E:=H (F,0)
    simpa [wedgeMixed,wedge4] using E
#print axioms torus_inv
#print axioms actual_mixed_sign
#print axioms actual_mixed_gram
#print axioms wedgeMixed_actual
#print axioms innerMixed_actual
#print axioms starMixed_hodge
end AdS5CFT4.Localization.TensorTorus
