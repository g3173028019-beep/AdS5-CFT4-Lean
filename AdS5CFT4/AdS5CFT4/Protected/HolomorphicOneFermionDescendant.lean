import AdS5CFT4.Protected.GauginoBilinearWick
import AdS5CFT4.Protected.NumberPrimary
import AdS5CFT4.Protected.SingleParticleQuadraticGround
/-! A selected free one-fermion scalar supercharge component:
Q F = Σ_i ψ_i ∂_i F on actual finite-color holomorphic polynomials.
Its normalization is the unit canonical scalar/fermion pair input.
The measured Gaussian plus original CAR give the descendant Gram,
without a planar limit or a claim of the full interacting Q complex. -/
noncomputable section
namespace AdS5CFT4.Protected.OneFermion
open AdS5CFT4.Protected.Gaugino MvPolynomial Finset MeasureTheory Complex
open Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev Poly(ι:Type*):=MvPolynomial ι ℂ
abbrev Fock(ι:Type*)[Fintype ι]:=F (Fintype.card ι)

def mark(i:ι):Mode (Fintype.card ι):=((Fintype.equivFin ι) i,0,false)
lemma mode_delta(i j:ι):kr (mark i) (mark j)=kr i j:=by
 unfold mark
 rw [mode_kr]
 simp [kr,(Fintype.equivFin ι).injective.eq_iff]

/-- Original scalar-polynomial evaluation with the literal
one-fermion vector. The bra uses the actual exterior annihilator. -/
def qField(F:Poly ι)(z:ι→ℂ):Fock ι:=
 ∑i:ι,eval z (pderiv i F) • create (mark i) 1
def qBra(F:Poly ι)(z:ι→ℂ):Fock ι→ₗ[ℂ]Fock ι:=
 ∑i:ι,conj (eval z (pderiv i F)) • remove (mark i)
def density(F G:Poly ι)(z:ι→ℂ):ℂ:=
 ∑i:ι,conj (eval z (pderiv i F))*eval z (pderiv i G)

/-- True original pointwise exterior contraction before the scalar
Gaussian expectation is taken. -/
theorem actual_q_pair(F G:Poly ι)(z:ι→ℂ):
 qBra F z (qField G z)=density F G z • (1:Fock ι):=by
 unfold qBra qField density
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,oneWick,mode_delta,smul_smul]
 simp_rw [←sum_smul,smul_smul,←sum_smul]
 apply congrArg (fun c:ℂ=> c • (1:Fock ι))
 simp only [kr]
 simp_rw [mul_ite,mul_one,mul_zero]
 simp [mul_comm]

lemma derivative_measured_adjoint(i:ι)(F G:Poly ι):
 Gaussian.inner (pderiv i F) (pderiv i G)=Gaussian.inner F (X i*pderiv i G):=by
 rw [←inner_conj (pderiv i G) (pderiv i F),←actual_adjoint,inner_conj]

lemma q_integrable(F G:Poly ι):Integrable (density F G) (Gaussian.ensemble ι):=by
 unfold density
 exact integrable_finsetSum _ (fun i _=>Gaussian.integrable_pair (pderiv i F) (pderiv i G))

/-- Every homogeneous scalar state, including every actual
multi-trace superposition, has the same exact degree factor. -/
theorem actual_q_Gram(F G:Poly ι)(p:ℕ)(hG:G.IsHomogeneous p):
 (∫z,density F G z ∂Gaussian.ensemble ι)=(p:ℂ)*Gaussian.inner F G:=by
 unfold density
 rw [integral_finsetSum _ (fun i _=>Gaussian.integrable_pair (pderiv i F) (pderiv i G))]
 change (∑i,Gaussian.inner (pderiv i F) (pderiv i G))=_
 simp_rw [derivative_measured_adjoint]
 rw [←inner_sum_right,hG.sum_X_mul_pderiv,AdS5CFT4.Protected.NumberPrimary.inner_nsmul]

open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_homogeneous)

theorem actual_SPO_descendant(N p:ℕ):
 (∫z,density (projectedSingle N p) (projectedSingle N p) z ∂Gaussian.ensemble (Fin N×Fin N))=
 (p:ℂ)*Gaussian.inner (projectedSingle N p) (projectedSingle N p):=
 actual_q_Gram _ _ p (projected_homogeneous N p)

/-- Distinct measured orthogonal homogeneous states remain orthogonal
in the selected descendant construction, even at finite rank. -/
theorem q_orthogonality(F G:Poly ι)(p:ℕ)(hG:G.IsHomogeneous p)(h:Gaussian.inner F G=0):
 (∫z,density F G z ∂Gaussian.ensemble ι)=0:=by
 rw [actual_q_Gram F G p hG,h,mul_zero]

#print axioms actual_q_pair
#print axioms actual_q_Gram
#print axioms actual_SPO_descendant
#print axioms q_orthogonality
end AdS5CFT4.Protected.OneFermion
