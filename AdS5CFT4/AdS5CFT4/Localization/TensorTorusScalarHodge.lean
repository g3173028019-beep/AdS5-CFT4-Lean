import AdS5CFT4.Localization.TensorTorusMixedGram
/-! # The remaining zero-mode chiral tensor sector
H=T3+v∧du∧dv has T3 purely external (ordered complements 123,023,013,012),
v an external one-form. This sector is wedge- and metric-orthogonal to
the mixed two-form/one-torus-index sector. The original 6d Hodge equation
therefore introduces one massless scalar, not a second independent vector. -/
open Matrix Real Finset
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus
abbrev ScalarTensor:=X4×X4

def tripleBasis(i:Fin 4):Fin 3→Fin 4:=
  (![![1,2,3],![0,2,3],![0,1,3],![0,1,2]]:Fin 4→Fin 3→Fin 4) i
def externalBasis(i:Fin 4):Fin 3→Fin 6:=fun k↦Fin.castAdd 2 (tripleBasis i k)
def scalarBasis(i:Fin 4):Fin 3→Fin 6:=![Fin.castAdd 2 i,4,5]
def externalIndex(i:Fin 4):Fin 3→(Fin 4⊕Fin 2):=fun k↦Sum.inl (tripleBasis i k)
def scalarIndex(i:Fin 4):Fin 3→(Fin 4⊕Fin 2):=![Sum.inl i,Sum.inr 0,Sum.inr 1]
def scalarSign(i j:Fin 4):ℤ:=wordSign (Fin.append (scalarBasis i) (externalBasis j))
def exteriorGram(i j:Fin 4):ℝ:=(etaInv.submatrix (tripleBasis i) (tripleBasis j)).det
def scalarGram(x y A:ℝ)(i j:Fin 4):ℝ:=((ambientInv x y A).submatrix (scalarIndex i) (scalarIndex j)).det
theorem actual_scalar_sign:∀i j,scalarSign i j=if i=j then (-1)^i.val else 0:=by decide
set_option maxHeartbeats 500000 in
theorem actual_ext_gram(i j:Fin 4):
    exteriorGram i j=if i=j then (if i=0 then 1 else -1) else 0:=by
  rw [exteriorGram,Matrix.det_fin_three]
  fin_cases i <;>fin_cases j <;>norm_num [etaInv,tripleBasis,Matrix.submatrix_apply]
theorem actual_scalar_gram(x y A:ℝ)(Y:0<y)(P:0<A)(i j:Fin 4):
    scalarGram x y A i j=etaInv i j/A^2:=by
  rw [scalarGram,Matrix.det_fin_three]
  simp [ambientInv,scalarIndex,torusInv,Matrix.submatrix_apply]
  field_simp [Y.ne',P.ne'];ring
set_option maxHeartbeats 1000000 in
theorem mixed_scalar_wedge_orthogonal:
    (∀p i j,wordSign (Fin.append (mixedBasis p i) (externalBasis j))=0)∧
    (∀p i j,wordSign (Fin.append (mixedBasis p i) (scalarBasis j))=0):=by decide
theorem mixed_scalar_metric_orthogonal(x y A:ℝ)(p:Fin 6)(i:Fin 2)(j:Fin 4):
    ((ambientInv x y A).submatrix (mixedIndex p i) (externalIndex j)).det=0∧
    ((ambientInv x y A).submatrix (mixedIndex p i) (scalarIndex j)).det=0:=by
  constructor <;>rw [Matrix.det_fin_three] <;>
    simp [ambientInv,mixedIndex,externalIndex,scalarIndex,Matrix.submatrix_apply]
def wedge13(v T:X4):ℝ:=v 0*T 0-v 1*T 1+v 2*T 2-v 3*T 3
def dot1(v w:X4):ℝ:= -v 0*w 0+v 1*w 1+v 2*w 2+v 3*w 3
def dot3(T U:X4):ℝ:= T 0*U 0-T 1*U 1-T 2*U 2-T 3*U 3
theorem actual_wedge13(v T:X4):
    (∑i:Fin 4,∑j:Fin 4,(scalarSign i j:ℝ)*v i*T j)=wedge13 v T:=by
  simp [actual_scalar_sign,Fin.sum_univ_succ,wedge13];ring
theorem actual_dot3(T U:X4):
    (∑i:Fin 4,∑j:Fin 4,exteriorGram i j*T i*U j)=dot3 T U:=by
  simp [actual_ext_gram,Fin.sum_univ_succ,dot3];ring
theorem actual_dot1(x y A:ℝ)(Y:0<y)(P:0<A)(v w:X4):
    A*(∑i:Fin 4,∑j:Fin 4,scalarGram x y A i j*v i*w j)=dot1 v w/A:=by
  simp [actual_scalar_gram x y A Y P,etaInv,Fin.sum_univ_succ,dot1]
  field_simp [P.ne'];ring

def star13(v:X4):X4:=![-v 0,-v 1,v 2,-v 3]
theorem star13_sq(v:X4):star13 (star13 v)=v:=by
  ext i;fin_cases i <;>simp [star13]
def starScalar(A:ℝ)(H:ScalarTensor):ScalarTensor:=((1/A)•star13 H.2,A•star13 H.1)
def wedgeScalar(H K:ScalarTensor):ℝ:=wedge13 H.2 K.1-wedge13 K.2 H.1
def innerScalar(A:ℝ)(H K:ScalarTensor):ℝ:=A*dot3 H.1 K.1+dot1 H.2 K.2/A
theorem actual_scalar_hodge(A:ℝ)(P:0<A)(H K:ScalarTensor):
    wedgeScalar H (starScalar A K)=innerScalar A H K:=by
  simp [wedgeScalar,innerScalar,starScalar,star13,wedge13,dot1,dot3,Pi.smul_apply]
  field_simp [P.ne'];ring
theorem scalar_self_dual(A:ℝ)(P:0<A)(T v:X4):
    starScalar A (T,v)=(T,v)↔T=(1/A)•star13 v:=by
  constructor
  · intro H
    exact (congrArg Prod.fst H).symm
  · intro H;subst T
    apply Prod.ext
    · rfl
    · ext i;fin_cases i <;>simp [starScalar,star13,Pi.smul_apply] <;>field_simp [P.ne']
#print axioms actual_scalar_gram
#print axioms mixed_scalar_wedge_orthogonal
#print axioms mixed_scalar_metric_orthogonal
#print axioms actual_scalar_hodge
#print axioms scalar_self_dual
end AdS5CFT4.Localization.TensorTorus
