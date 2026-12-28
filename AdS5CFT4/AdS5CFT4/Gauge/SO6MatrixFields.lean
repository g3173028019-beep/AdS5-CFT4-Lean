import AdS5CFT4.Gauge.SO6MatrixAction
/-! Original finite-color SO(6) two-form contraction and covariant
fields. The 5d parity-even component action has its true two-form
factor 1/2; the scalar kinetic normalization is unchanged.
Spacetime contraction is in a local orthonormal frame (one timelike
sign); this local proof neither removes nor fixes Chern-Simons terms.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators
abbrev Ix:=Fin 5
def lorentz(i:Ix):ℝ:=if i=0 then -1 else 1

def componentContract(S F:Mat):ℝ:=
  ∑i:Fin 6,∑j:Fin 6,∑k:Fin 6,∑l:Fin 6,S i k*S j l*F i j*F k l

theorem actual_twoform_contraction {S F:Mat}(hs:Sᵀ=S)(hf:Fᵀ= -F):
    componentContract S F= -((S*F*S*F).trace):=by
  have E:(S*F*S*Fᵀ).trace=componentContract S F:=by
    rw [Matrix.mul_assoc S F S]
    unfold componentContract Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro l _
    have K:S l j=S j l:=by
      exact congrFun (congrFun hs j) l
    rw [K];ring
  rw [hf,mul_neg,Matrix.trace_neg] at E
  exact E.symm

theorem inverse_symmetric {T:Mat}(h:Tᵀ=T):(T⁻¹)ᵀ=T⁻¹:=by
  rw [Matrix.transpose_nonsing_inv,h]

theorem true_twoform_density {T F:Mat}(hs:Tᵀ=T)(hf:Fᵀ= -F):
    -(componentContract T⁻¹ F)/8=gaugeDensity T F:=by
  rw [actual_twoform_contraction (inverse_symmetric hs) hf]
  simp [gaugeDensity,quadratic]

def cov(g:ℝ)(A X Xd:Mat):Mat:=Xd+g•bracket A X
def curvature(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)(i j:Ix):Mat:=
  dA i j-dA j i+g•bracket (A i) (A j)

theorem curvature_antisymmetric(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)(i j:Ix):
    curvature g A dA i j= -curvature g A dA j i:=by
  unfold curvature bracket
  module

theorem bracket_transpose (A B:Mat):(bracket A B)ᵀ= -bracket Aᵀ Bᵀ:=by
  unfold bracket
  rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul]
  abel

theorem cov_symmetric {A T Xd:Mat}(ha:Aᵀ= -A)(ht:Tᵀ=T)(hd:Xdᵀ=Xd)(g:ℝ):
    (cov g A T Xd)ᵀ=cov g A T Xd:=by
  unfold cov
  rw [Matrix.transpose_add,Matrix.transpose_smul,bracket_transpose,ha,ht,hd]
  unfold bracket
  simp only [neg_mul,mul_neg]
  module

theorem curvature_skew {A:Ix→Mat}{dA:Ix→Ix→Mat}
    (ha:∀i,(A i)ᵀ= -A i)(hd:∀i j,(dA i j)ᵀ= -dA i j)(g:ℝ)(i j:Ix):
    (curvature g A dA i j)ᵀ= -curvature g A dA i j:=by
  unfold curvature
  rw [Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul,bracket_transpose,ha,ha,hd,hd]
  unfold bracket
  simp only [neg_mul,mul_neg,neg_neg]
  module

def displacement(T F:Mat):Mat:=T⁻¹*F*T⁻¹
def scalarCurrent(T P:Mat):Mat:=bracket T⁻¹ P

theorem displacement_skew {T F:Mat}(ht:Tᵀ=T)(hf:Fᵀ= -F):
    (displacement T F)ᵀ= -displacement T F:=by
  unfold displacement
  rw [Matrix.transpose_mul,Matrix.transpose_mul,inverse_symmetric ht,hf]
  noncomm_ring

theorem scalar_current_skew {T P:Mat}(ht:Tᵀ=T)(hp:Pᵀ=P):
    (scalarCurrent T P)ᵀ= -scalarCurrent T P:=by
  unfold scalarCurrent
  rw [bracket_transpose,inverse_symmetric ht,hp]

def parityEvenKinetic(T:Mat)(P:Ix→Mat)(F:Ix→Ix→Mat):ℝ:=
  (∑i:Ix,lorentz i*scalarDensity T (P i))+
    ∑i:Ix,∑j:Ix,lorentz i*lorentz j*gaugeDensity T (F i j)

#print axioms actual_twoform_contraction
#print axioms true_twoform_density
#print axioms cov_symmetric
#print axioms curvature_skew
#print axioms displacement_skew
end AdS5CFT4.Gauge.SO6
