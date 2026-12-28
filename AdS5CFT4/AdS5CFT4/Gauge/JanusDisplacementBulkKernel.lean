import AdS5CFT4.Gauge.JanusDisplacementNormalization
import AdS5CFT4.Protected.BoundaryTTBulk
/-! The literal massless marginal scalar has the same radial order-two
Bessel equation as a TT shear, but not its gravitational action.
Use independent axiodilaton kinetic normalization and actual scalar
gradient contraction in Euclidean AdS5. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusDisplacement
open AdS5CFT4.Gauge.ShearSpectral AdS5CFT4.Protected.Tau AdS5CFT4.Protected.BoundaryTT
open Real Filter Set MeasureTheory
open scoped Topology
def density(L K z du dx:ℝ):ℝ:=(L/z)^5*K*(z/L)^2*(du^2+dx^2)
def cosineMode(q z x:ℝ):ℝ:=U (q*z)*cos (q*x)
def sineMode(q z x:ℝ):ℝ:=U (q*z)*sin (q*x)
theorem scalar_mode_jet {q z:ℝ}(hq:0<q)(hz:0<z)(x:ℝ):
    HasDerivAt (fun t=>cosineMode q t x) (q*V (q*z)*cos (q*x)) z ∧
    HasDerivAt (fun t=>sineMode q t x) (q*V (q*z)*sin (q*x)) z ∧
    HasDerivAt (cosineMode q z) (-q*U (q*z)*sin (q*x)) x ∧
    HasDerivAt (sineMode q z) (q*U (q*z)*cos (q*x)) x:=by
  have W:HasDerivAt (fun t:ℝ=>U (q*t)) (q*V (q*z)) z:=by
    have R:HasDerivAt (fun t:ℝ=>q*t) q z:=by simpa using (hasDerivAt_id' z).const_mul q
    convert (vacuum_wave (mul_pos hq hz)).1.comp z R using 1
    · rfl
    · ring
  refine ⟨W.mul_const _,W.mul_const _,?_,?_⟩
  · convert (((hasDerivAt_id' x).const_mul q).cos.const_mul (U (q*z))) using 1
    · rfl
    · ring
  · convert (((hasDerivAt_id' x).const_mul q).sin.const_mul (U (q*z))) using 1
    · rfl
    · ring
theorem actual_scalar_density {L q z:ℝ}(hl:0<L)(hq:0<q)(hz:0<z)(K x:ℝ):
    density L K z (deriv (fun t=>cosineMode q t x) z) (deriv (cosineMode q z) x)+
      density L K z (deriv (fun t=>sineMode q t x) z) (deriv (sineMode q z) x)=
      L^3*K*physicalEnergy q z:=by
  obtain ⟨A,B,C,D⟩:=scalar_mode_jet hq hz x
  rw [A.deriv,B.deriv,C.deriv,D.deriv]
  unfold density physicalEnergy
  have F:(L/z)^5*K*(z/L)^2=L^3*K/z^3:=by field_simp [hl.ne',hz.ne'] <;>ring
  rw [F]
  calc
    _=(L^3*K/z^3)*(q^2*(U (q*z)^2+V (q*z)^2)*(sin (q*x)^2+cos (q*x)^2)):=by ring
    _=_:=by rw [sin_sq_add_cos_sq];ring
theorem scalar_response_prefactor (L G10 b:ℝ):
    scalarResponseCoefficient L G10 b 0=24*L^3*tauKinetic L G10 b 0/π^2:=by
  unfold scalarResponseCoefficient
  norm_num
  ring
/-- Connected Euclidean generator is minus the canonical Dirichlet
action; the source second variation removes the action's 1/2. -/
def relativeScalarKernel(L G10 b μ q ε:ℝ):ℝ:=
  -L^3*tauKinetic L G10 b 0*q^4*(subWork (q*ε)-subWork (μ*ε))
theorem actual_scalar_momentum_log (L G10 b:ℝ){μ q:ℝ}(hμ:0<μ)(hq:0<q):
    Tendsto (relativeScalarKernel L G10 b μ q) (𝓝[>] (0:ℝ))
      (𝓝 (-π^2*scalarResponseCoefficient L G10 b 0/192*(q^2)^2*log (q^2/μ^2))) :=by
  have H:=(actual_relative_work hq hμ).const_mul (-L^3*tauKinetic L G10 b 0*q^4)
  convert H using 2
  · rfl
  · rw [scalar_response_prefactor,show q^2/μ^2=(q/μ)^2 by ring,log_pow]
    norm_num
    field_simp [pi_ne_zero]
    ring
#print axioms scalar_mode_jet
#print axioms actual_scalar_density
#print axioms actual_scalar_momentum_log
end AdS5CFT4.Gauge.JanusDisplacement
