import AdS5CFT4.Protected.AnalyticSpinTwoSpacetime
import AdS5CFT4.Protected.AnalyticSpinTwoInternal
import AdS5CFT4.Protected.AnalyticVectorChart
/-! Derivative-subtracted top component of the analytic half-BPS
superfield. Projection and two-leg difference read are actual
spinorial and harmonic chart derivatives. The identification of these
projected components as protected SCFT primaries remains the
independently supplied analytic-superspace representation input. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open Matrix RoundFive
def topCoeff(m n:ℕ)(a b c d e:ℂ):ℂ:=
 -(m:ℂ)*((m:ℂ)+1)*a^2*c-(n:ℂ)*((n:ℂ)+1)*b^2*d-(m:ℂ)*n*a*b*e
def primaryTop(m n:ℕ)(a b c d e:ℂ):ℂ:=
 topCoeff m n a b c d e-deriv (intB m n a b c d e) 0/((m:ℂ)+n+2)-
 deriv (deriv (intC m n a b c d e)) 0/(((m:ℂ)+n+1)*((m:ℂ)+n+2))
theorem primary_top_difference(m n:ℕ)(a b c d e:ℂ):
 primaryTop m n a b c d e=
 -((m:ℂ)*n*((m:ℂ)+1)*((n:ℂ)+1))/(((m:ℂ)+n+1)*((m:ℂ)+n+2))*(c+d-e)*(a-b)^2:=by
 unfold primaryTop topCoeff
 rw [original_B_derivative,original_C_derivative]
 unfold intU L1 L2
 have H:((m:ℂ)+n+1)≠0:=by exact_mod_cast (show m+n+1≠0 by omega)
 have J:((m:ℂ)+n+2)≠0:=by exact_mod_cast (show m+n+2≠0 by omega)
 field_simp [H,J] <;>ring
theorem scalar_primary_orthogonal(p:ℕ)(a c:ℂ):primaryTop p 0 a 0 c 0 0=0:=by rw [primary_top_difference];simp
lemma det_sub_expand(B C:M):(B-C).det=B.det+C.det-mixedDet B C:=by
 simp only [Matrix.det_fin_two,Matrix.sub_apply];unfold mixedDet;ring
lemma inverse_det_difference(y z:M)(hy:y.det≠0)(hz:z.det≠0):
 (y⁻¹-z⁻¹).det=(y-z).det/(y.det*z.det):=by
 rw [det_sub_expand,inv_det' y hy,inv_det' z hz,inverse_mixed y z hy hz,det_sub_expand]
 field_simp [hy,hz] <;>ring
def originalTop(m n:ℕ)(a b:ℂ)(y z:M):ℂ:=primaryTop m n a b y⁻¹.det z⁻¹.det (mixedDet y⁻¹ z⁻¹)
/-- Explicit R-harmonic difference factor, with numerator the actual
Plücker scalar of the two external polarizations. -/
theorem original_top(m n:ℕ)(a b:ℂ)(y z:M)(hy:y.det≠0)(hz:z.det≠0):
 originalTop m n a b y z=
 -((m:ℂ)*n*((m:ℂ)+1)*((n:ℂ)+1))/(((m:ℂ)+n+1)*((m:ℂ)+n+2))*
 ((y-z).det/(y.det*z.det))*(a-b)^2:=by
 rw [originalTop,primary_top_difference,←det_sub_expand,inverse_det_difference y z hy hz]
lemma R_reduction(k:ℕ)(u v w:M)(hu:(u-w).det≠0)(hv:(v-w).det≠0):
 scalar (Y u) (Y v)*scalar (Y u) (Y w)*scalar (Y v) (Y w)^(k+1)*
 ((u-w-(v-w)).det/((u-w).det*(v-w).det))=
 (scalar (Y u) (Y v))^2*scalar (Y v) (Y w)^k:=by
 simp only [Y_pair,show u-w-(v-w)=u-v by abel,pow_succ]
 field_simp [hu,hv] <;>ring
set_option maxHeartbeats 500000 in
/-- True 2,p,p short spin-two descendant coefficient; it has the
scalar-scalar-spin-two conformal factor and the integral harmonic
structure with degree p-2 on the exchanged KK leg. -/
theorem mixed_primary(k:ℕ)(a b:ℂ)(u v w:M)(hu:(u-w).det≠0)(hv:(v-w).det≠0):
 scalar (Y u) (Y v)*scalar (Y u) (Y w)*scalar (Y v) (Y w)^(k+1)*
 originalTop 1 (k+1) a b (u-w) (v-w)=
 -2*((k:ℂ)+1)*((k:ℂ)+2)/(((k:ℂ)+3)*((k:ℂ)+4))*(a-b)^2*
 ((scalar (Y u) (Y v))^2*scalar (Y v) (Y w)^k):=by
 rw [original_top 1 (k+1) a b _ _ hu hv]
 let Q:ℂ:= -2*((k:ℂ)+1)*((k:ℂ)+2)/(((k:ℂ)+3)*((k:ℂ)+4))
 have E: -((1:ℂ)*(↑(k+1:ℕ))*(1+1)*(↑(k+1:ℕ)+1))/((1+↑(k+1:ℕ)+1)*(1+↑(k+1:ℕ)+2))=Q:=by
   dsimp [Q];push_cast;congr 1 <;>ring
 rw [Nat.cast_one,E]
 calc
  _=Q*(a-b)^2*(scalar (Y u) (Y v)*scalar (Y u) (Y w)*scalar (Y v) (Y w)^(k+1)*
 ((u-w-(v-w)).det/((u-w).det*(v-w).det))):=by ring
  _=_:=by rw [R_reduction k u v w hu hv]
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.primary_top_difference
#print axioms AdS5CFT4.Protected.Analytic.mixed_primary
