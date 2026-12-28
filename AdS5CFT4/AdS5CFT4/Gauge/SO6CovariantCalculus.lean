import AdS5CFT4.Gauge.SO6GaugeVariation
/-! Noncommuting covariant differential calculus. In the actual local
Cartesian 5d chart, ordinary second coordinate derivatives commute.
The following formulas are the genuine induced jets from the affine
connection; they are not independent algebraic curvature relations.
No trace or T,F commutativity is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear (EntryJet actual_inverse_derivative)

theorem cov_product(g:ℝ)(A X Y Xd Yd:Mat):
    cov g A (X*Y) (Xd*Y+X*Yd)=cov g A X Xd*Y+X*cov g A Y Yd:=by
  unfold cov bracket
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,smul_sub,smul_smul,Matrix.mul_assoc]
  module

theorem cov_bracket(g:ℝ)(A X Y Xd Yd:Mat):
    cov g A (bracket X Y) (bracket Xd Y+bracket X Yd)=
      bracket (cov g A X Xd) Y+bracket X (cov g A Y Yd):=by
  unfold cov bracket
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,smul_sub,smul_smul,Matrix.mul_assoc]
  module

theorem trace_cov(g:ℝ)(A X Xd:Mat):
    (cov g A X Xd).trace=Xd.trace:=by
  unfold cov bracket
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_mul_comm A X]
  simp

theorem actual_cov_inverse {T:Mat}(hn:T.det≠0)(g:ℝ)(A Td:Mat):
    cov g A T⁻¹ (-T⁻¹*Td*T⁻¹)= -T⁻¹*cov g A T Td*T⁻¹:=by
  have L:=Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hn)
  have R:=Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hn)
  unfold cov bracket
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,neg_mul,mul_neg]
  have X:(T⁻¹*(A*T-T*A)*T⁻¹)=T⁻¹*A*(T*T⁻¹)-(T⁻¹*T)*A*T⁻¹:=by noncomm_ring
  rw [X,L,R,mul_one,one_mul]
  simp only [smul_sub,neg_add]
  module

/-- A true derivative along the chosen coordinate direction for an
inverse field is supplied by the generic resolvent derivative. -/
theorem cov_inverse_from_actual_field {T:ℝ→Mat}{Td:Mat}{t:ℝ}
    (dT:EntryJet T Td t)(hn:(T t).det≠0)(g:ℝ)(A:Mat):
    EntryJet (fun y=>(T y)⁻¹) (-(T t)⁻¹*Td*(T t)⁻¹) t ∧
    cov g A (T t)⁻¹ (-(T t)⁻¹*Td*(T t)⁻¹)= -(T t)⁻¹*cov g A (T t) Td*(T t)⁻¹:=
  ⟨actual_inverse_derivative dT hn,actual_cov_inverse hn g A Td⟩

def cov2(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)
    (X:Mat)(dX:Ix→Mat)(ddX:Ix→Ix→Mat)(i j:Ix):Mat:=
  cov g (A i) (cov g (A j) X (dX j))
    (ddX i j+g•(bracket (dA i j) X+bracket (A j) (dX i)))

theorem actual_cov_commutator(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)
    (X:Mat)(dX:Ix→Mat)(ddX:Ix→Ix→Mat)(i j:Ix)(comm:ddX i j=ddX j i):
    cov2 g A dA X dX ddX i j-cov2 g A dA X dX ddX j i=
      g•bracket (curvature g A dA i j) X:=by
  unfold cov2 cov curvature bracket
  rw [comm]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub,smul_smul,Matrix.mul_assoc]
  module

def curvaturePart(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)(ddA:Ix→Ix→Ix→Mat)
    (a i j:Ix):Mat:=
  ddA a i j-ddA a j i+g•(bracket (dA a i) (A j)+bracket (A i) (dA a j))

def curvatureCov(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)(ddA:Ix→Ix→Ix→Mat)
    (a i j:Ix):Mat:=
  cov g (A a) (curvature g A dA i j) (curvaturePart g A dA ddA a i j)

theorem actual_Bianchi(g:ℝ)(A:Ix→Mat)(dA:Ix→Ix→Mat)(ddA:Ix→Ix→Ix→Mat)
    (sym:∀i j k,ddA i j k=ddA j i k)(i j k:Ix):
    curvatureCov g A dA ddA i j k+curvatureCov g A dA ddA j k i+
      curvatureCov g A dA ddA k i j=0:=by
  unfold curvatureCov curvaturePart cov curvature bracket
  rw [sym j k i,sym k i j,sym i j k]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub,smul_smul,Matrix.mul_assoc]
  module

/-- Covariant product inside the trace: literal integration-by-parts
density in a constant-metric chart, before any boundary conditions. -/
theorem actual_covariant_IBP(g:ℝ)(A X Y Xd Yd:Mat):
    (Xd*Y+X*Yd).trace=
      (cov g A X Xd*Y).trace+(X*cov g A Y Yd).trace:=by
  rw [←Matrix.trace_add,←cov_product]
  exact (trace_cov ..).symm

#print axioms cov_product
#print axioms cov_inverse_from_actual_field
#print axioms actual_cov_commutator
#print axioms actual_Bianchi
#print axioms actual_covariant_IBP
end AdS5CFT4.Gauge.SO6
