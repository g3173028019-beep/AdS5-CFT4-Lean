import AdS5CFT4.Protected.SO6RectangularBasisCard
import AdS5CFT4.Protected.SO6RectangularENorm
/-! Measured physical normalized-generator SO6 double-trace
Gram in the actual original finite-rank basis. No assumption
of mutually orthogonal trace operators. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]
def d(N:ℕ):ℂ:=(N:ℂ)^2-1

theorem physical_Gram(hN:0<N)(B:TraceBasis N ι):
 Gaussian.inner (polynomialFrame B SixSinglet.C2) (polynomialFrame B SixSinglet.C2)=96*d N*(3*d N+1) ∧
 Gaussian.inner (polynomialFrame B SixSinglet.C2) (polynomialFrame B SixSinglet.E2)=48*d N*(d N+7) ∧
 Gaussian.inner (polynomialFrame B SixSinglet.E2) (polynomialFrame B SixSinglet.E2)=24*d N*(7*d N+9):=by
 rw [frame_C,frame_E,C_norm,CE_gram,E_norm,Fintype.card_fin,actual_basis_card hN B]
 unfold d
 constructor
 · ring
 · constructor <;>ring

theorem gram_det(hN:0<N)(B:TraceBasis N ι):
 Gaussian.inner (polynomialFrame B SixSinglet.C2) (polynomialFrame B SixSinglet.C2)*
 Gaussian.inner (polynomialFrame B SixSinglet.E2) (polynomialFrame B SixSinglet.E2)-
 (Gaussian.inner (polynomialFrame B SixSinglet.C2) (polynomialFrame B SixSinglet.E2))^2=
 46080*(d N)^2*(d N-1)*(d N+2):=by
 rw [(physical_Gram hN B).1,(physical_Gram hN B).2.1,(physical_Gram hN B).2.2]
 ring

#print axioms physical_Gram
#print axioms gram_det
end AdS5CFT4.Protected.RectangularGram
