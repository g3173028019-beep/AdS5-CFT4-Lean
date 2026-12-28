import AdS5CFT4.Localization.OrientifoldFluxDictionary
import AdS5CFT4.Localization.OrientifoldRP4Geometry
import AdS5CFT4.Localization.D5Wrapped
import AdS5CFT4.Localization.WilsonDisk
/-! # The independent classical spinor line probe on the projective equator
The local AdS₂×RP⁴ D5 description with zero worldvolume electric field
and the permitted O3/discrete torsion sector is the supplied physical
probe (Giombi--Offertaler 2006.10852 §3.2). RP⁴ is nonorientable, so
an ordinary globally oriented D5 without the orientifold data is not
being asserted. Verify local metric determinant, genuine antipodal
covering volume and regulated disk action, with all factors fixed
by the independently measured RP⁵ five-form flux.
-/
noncomputable section
open Real Filter Set Matrix Metric MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.OrientifoldRP4Probe
open CircleImageFlux WilsonDisk

/-- Local round induced density at the equator and zero field. -/
theorem actual_zeroFlux_density{a b:ℝ}(A:0<a)(B:0<b)(x y z:ℝ)(J:0≤D5Flux.jac x y z):
    sqrt (-(D5Flux.wrapped a b 0 (π/2) x y z).det)=sqrt (a*b)*D5Flux.jac x y z:=by
  have H:=D5Flux.wrapped_density A B (e:=0) (by norm_num) (π/2) x y z J
  simpa using H

/-- Genuine product of measured local worldsheet area and quotient internal volume;
the same-cutoff perimeter counterterm wraps the identical RP⁴. -/
def T5(L gs α:ℝ):ℝ:=L^6/((2*π)^5*gs*α^3)
def cutoffAction(L gs α R ε:ℝ):ℝ:=
    ∫_:RP4,T5 L gs α*cutoffArea R ε ∂angularRP4
def counterterm(L gs α R ε:ℝ):ℝ:=
    ∫_:RP4,T5 L gs α*properPerimeter R ε ∂angularRP4
def logWeight(L gs α R ε:ℝ):ℝ:=-cutoffAction L gs α R ε+counterterm L gs α R ε

theorem action_measured(L gs α R ε:ℝ):
    logWeight L gs α R ε=-(angularRP4.real univ*T5 L gs α)*renArea R ε:=by
  unfold logWeight cutoffAction counterterm renArea
  simp_rw [integral_const,smul_eq_mul]
  ring

theorem classical_spinor_exponent{L gs α r R N5:ℝ}(L0:0<L)(G:0<gs)(A:0<α)(r0:0<r)(R0:0<R)
    (F:OrientifoldFluxDictionary.measuredFlux gs 1 (L^4) r r0=(2*π)^4*α^2*N5):
    Tendsto (logWeight L gs α R) (𝓝[>] (0:ℝ)) (𝓝 (2*N5/(3*π)*(L^2/α))) :=by
  have C:L^4=8*π*gs*α^2*N5:=(OrientifoldFluxDictionary.flux_radius G r0 1 (L^4) N5).mp F
  have T:angularRP4.real univ*T5 L gs α=N5*(L^2/α)/(3*π^2):=by
    rw [actual_RP4_area,T5,show L^6=L^2*L^4 by ring,C]
    field_simp [G.ne',A.ne',Real.pi_ne_zero]
    <;>ring
  have H:=(renArea_limit R0).const_mul (-(angularRP4.real univ*T5 L gs α))
  simp_rw [←action_measured] at H
  rw [T] at H
  convert H using 1 <;>field_simp [Real.pi_ne_zero,A.ne'] <;>ring

#print axioms actual_RP4_area
#print axioms actual_zeroFlux_density
#print axioms classical_spinor_exponent
end AdS5CFT4.Localization.OrientifoldRP4Probe
