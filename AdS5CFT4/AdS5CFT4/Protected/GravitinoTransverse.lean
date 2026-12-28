import AdS5CFT4.Protected.GravitinoInternalConstraint
/-! On the genuine gamma-traceless transverse vector-spinor jets,
the induced Rarita–Schwinger equation reduces to a Dirac
contraction on each *covariant vector* component. This algebra
does not discard the actual vector Levi-Civita connection:
that connection is retained in the physical jets below. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open scoped BigOperators
def diracVector(A:VectorJet)(a:I):V4:=∑b:I,ga b *ᵥ A b a
lemma metric_sum_left(a:I)(X:I→V4):
 (∑b:I,metric a b • X b)=(η a:ℂ) • X a:=by
 rw [sum_eq_single a]
 · simp [metric]
 · intro b hb h;simp [metric,Ne.symm h]
 · simp
lemma metric_sum_right(a:I)(X:I→V4):
 (∑b:I,metric b a • X b)=(η a:ℂ) • X a:=by
 rw [sum_eq_single a]
 · simp [metric]
 · intro b hb h;simp [metric,h]
 · simp
theorem transverse_mass(a:I)(ψ:VectorSpin)(h:gammaTrace ψ=0):
 fiveMass a ψ= -(η a:ℂ) • ψ a:=by
 unfold fiveMass
 simp_rw [gamma2_expand,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sum_sub_distrib,←Matrix.mulVec_mulVec,←Matrix.mulVec_sum,metric_sum_left]
 rw [show (∑c:I,ga c *ᵥψ c)=gammaTrace ψ from rfl,h,Matrix.mulVec_zero,zero_sub,neg_smul]
/-- Exact derivative part, with the raised output index sign. -/
theorem transverse_derivative(a:I)(A:VectorJet)
 (hJ:∀b:I,gammaTrace (A b)=0)(hD:covDiv A=0):
 fiveDerivative a A=(η a:ℂ) • diracVector A a:=by
 have E(b c:I):gamma3 a b c *ᵥ A b c=
   ga a *ᵥ(ga b *ᵥ(ga c *ᵥ A b c))-metric a b • (ga c *ᵥ A b c)+
    metric a c • (ga b *ᵥ A b c)-metric b c • (ga a *ᵥ A b c):=by
   rw [gamma3_expand]
   simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
 have E1(b:I):(∑c:I,ga a *ᵥ(ga b *ᵥ(ga c *ᵥ A b c)))=0:=by
   rw [←Matrix.mulVec_sum,←Matrix.mulVec_sum,show (∑c:I,ga c *ᵥ A b c)=gammaTrace (A b) from rfl,hJ,Matrix.mulVec_zero,Matrix.mulVec_zero]
 have E2(b:I):(∑c:I,metric a b • (ga c *ᵥ A b c))=0:=by
   rw [←smul_sum,show (∑c:I,ga c *ᵥ A b c)=gammaTrace (A b) from rfl,hJ,smul_zero]
 have E3(b:I):(∑c:I,metric a c • (ga b *ᵥ A b c))=(η a:ℂ) • (ga b *ᵥ A b a):=metric_sum_left a _
 have E4(b:I):(∑c:I,metric b c • (ga a *ᵥ A b c))=ga a *ᵥ((η b:ℂ) • A b b):=by
   rw [metric_sum_left,Matrix.mulVec_smul]
 have F(b:I):(∑c:I,gamma3 a b c *ᵥ A b c)=
   (η a:ℂ) • (ga b *ᵥ A b a)-ga a *ᵥ((η b:ℂ) • A b b):=by
   simp_rw [E,sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
   rw [E1,E2,E3,E4];simp
 unfold fiveDerivative
 simp_rw [F,sum_sub_distrib,←smul_sum,←Matrix.mulVec_sum]
 rw [show (∑b:I,(η b:ℂ) • A b b)=covDiv A from rfl,hD,Matrix.mulVec_zero]
 simp [diracVector]
theorem transverse_RS(m:ℂ)(a:I)(ψ:VectorSpin)(A:VectorJet)(hT:gammaTrace ψ=0)
 (hJ:∀b:I,gammaTrace (A b)=0)(hD:covDiv A=0):
 fiveRS m a ψ A=(η a:ℂ) • (diracVector A a-m • ψ a):=by
 unfold fiveRS
 rw [transverse_mass a ψ hT,transverse_derivative a A hJ hD]
 module
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.transverse_RS
