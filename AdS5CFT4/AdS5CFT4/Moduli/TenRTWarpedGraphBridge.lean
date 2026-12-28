import AdS5CFT4.Moduli.TenRTWarpedGraph
import AdS5CFT4.Moduli.TenRTWarpedPositive
/-! The physical T,Y-frame bridge into the selected angular-dependent
RT graph, including positivity of the extra contribution. Entire
internal inverse quadratic form is original T⁻¹ restricted to the
actual tangent space, not an assumed isotropic angular cost. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT.Warped
open Matrix Finset Real MeasureTheory Set
open scoped Matrix BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 500000

theorem physical_area_comparison {A B L:ℝ}(Ap:0<A)(Bp:0<B)(Lp:0<L)
    (T O:Mat6)(hT:T.det=1)(hO:Oᵀ*O=1)
    (positive:∀v:Fin (5+1)→ℝ,v≠0→0<pair T v v)(p:P3)(q:P5):
    L^5*sqrt (exGram A B p).det≤sqrt (graph8 A B (delta T O) L (fiber T O) p q).det:=
  by
  have D:0<delta T O:=delta_positive (n:=5) T O positive hO
  have G:(fiber T O).det=delta T O:=fiber_det (n:=5) T O hT hO
  have P:∀v:P5,v≠0→0<dotProduct v ((fiber T O).mulVec v):=fiber_positive (n:=5) T O hT hO positive
  exact graph_area_comparison Ap Bp D Lp (fiber T O) G P p q

theorem physical_area_strict {A B L:ℝ}(Ap:0<A)(Bp:0<B)(Lp:0<L)
    (T O:Mat6)(hT:T.det=1)(hO:Oᵀ*O=1)
    (positive:∀v:Fin (5+1)→ℝ,v≠0→0<pair T v v)(p:P3)(q:P5)(qn:q≠0):
    L^5*sqrt (exGram A B p).det<sqrt (graph8 A B (delta T O) L (fiber T O) p q).det:=by
  let Δ:=delta T O
  let K:=fiber T O
  have D:0<Δ:=delta_positive T O positive hO
  have H:K.det=Δ:=fiber_det T O hT hO
  have Kn:IsUnit K.det:=isUnit_iff_ne_zero.mpr (by rw [H];exact D.ne')
  have qP:0<dotProduct q (K⁻¹.mulVec q):=positive_inverse_strict K Kn (fiber_positive T O hT hO positive) q qn
  have E:0<L^10*A^3*((Δ*B/L^2)*dotProduct q (K⁻¹.mulVec q)):=by positivity
  change L^5*sqrt (exGram A B p).det<sqrt (graph8 A B Δ L K p q).det
  rw [←sqrt_sq (by positivity:0≤L^5),←sqrt_mul (sq_nonneg (L^5))]
  apply sqrt_lt_sqrt
  · rw [external_det Ap]
    positivity [ext_nonneg p]
  · rw [graph_det Ap D Lp K H,external_det Ap]
    nlinarith only [E]


#print axioms physical_area_comparison
#print axioms physical_area_strict
end AdS5CFT4.Moduli.TenRT.Warped
