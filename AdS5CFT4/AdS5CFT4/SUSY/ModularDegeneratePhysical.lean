import AdS5CFT4.SUSY.ModularDegeneratePath
import AdS5CFT4.SUSY.MarginalSpectralRead

/-! Physical scalar-primary raw marginal OPE coefficient
normalization for the previous selected degenerate ST
triplet. The actual cylinder source carries −2π².
The characteristic polynomial is not a claim that the
putative triplet exists in nonperturbative SYM. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Complex Matrix Finset Real MarginalSpectral

def physicalTripletPolynomial(a b c v s:ℂ):ℂ:=
  s^3-(4*π^4*Complex.normSq v*(Complex.normSq a+Complex.normSq b+Complex.normSq c):ℝ)*s+
    ((16*π^6*(v^3*a*b*c).re:ℝ):ℂ)

theorem actual_triplet_normalization(a b c v s:ℂ):
    tripletPolynomial (-cylinderTransition a) (-cylinderTransition b) (-cylinderTransition c) v s=
      physicalTripletPolynomial a b c v s:=by
  unfold tripletPolynomial physicalTripletPolynomial
  simp only [normSq_cylinder]
  have H:v^3*(-cylinderTransition a)*(-cylinderTransition b)*(-cylinderTransition c)=
      ((-8*π^6:ℝ):ℂ)*(v^3*a*b*c):=by
    simp only [actual_cylinder_read,Complex.real_smul]
    push_cast
    ring
  rw [H,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  push_cast
  ring

theorem actual_normalized_ST_slope(P:SpectralPath (Fin 3))(E:ℂ)
    (H:∀i j,P.H 0 i j=if i=j then E else 0)(F:P.e 0=E)(N:P.v 0≠0)
    (V:Source (Fin 3))(W:Covariant V tripletPhase (-1) rho)
    (A:∀v i j,V v i j=star (V v j i))(v:ℂ)
    (R:∀i j,V v i j=P.H1 0 i j)(C:Matrix (Fin 3) (Fin 3) ℂ)
    (B:∀i j,V 1 i j= -cylinderTransition (C i j)):
    physicalTripletPolynomial (C 1 0) (C 2 1) (C 0 2) v (P.e1 0)=0:=by
  rw [←actual_triplet_normalization,←B,←B,←B]
  exact actual_ST_degenerate_slope P E H F N V W A v R

#print axioms actual_triplet_normalization
#print axioms actual_normalized_ST_slope
end AdS5CFT4.SUSY.ModularSpectrum
