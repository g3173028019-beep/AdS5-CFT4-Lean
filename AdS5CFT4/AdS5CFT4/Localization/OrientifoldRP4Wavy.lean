import AdS5CFT4.Localization.OrientifoldRP4Probe
import AdS5CFT4.Localization.OrientifoldSpinorSlope
import AdS5CFT4.Localization.WavyBridge
/-! # Spinor defect external response on the genuine projective D5
Use the supplied orientifold-admissible internal RP4 at fixed equator
and zero worldvolume field, no coupling to frozen internal fluctuations.
The actual arbitrary Euclidean tangent metric determinant establishes
product area for this sector, including non-diagonal external tangents.
The true sphere quotient volume and measured RP5 flux fix the
physical stiffness. Reuse the original nonlinearly induced wavy
AdS5 surface, same-cutoff rim subtraction, exact second variation
and separated-point Abel inverse. No quantum string correction,
no worldvolume-mode mixing or general nonorientable defect claim.
-/
noncomputable section
open Real Filter Set Matrix MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.OrientifoldRP4Wavy
open OrientifoldRP4Probe WavyLine OrientifoldSpinorSlope

def metric(a b c A B C:ℝ):Matrix (Fin 2⊕Fin 4) (Fin 2⊕Fin 4) ℝ:=
  Matrix.fromBlocks (!![a,c;c,b]) 0 0 (D5Flux.sphereFour A B C)
theorem metric_det(a b c A B C:ℝ):
    (metric a b c A B C).det=(a*b-c^2)*(D5Flux.jac A B C)^2:=by
  rw [metric,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_two,D5Flux.four_det]
  simp <;> ring_nf <;> simp
theorem actual_density{a b c:ℝ}(P:0≤a*b-c^2)(A B C:ℝ)(J:0≤D5Flux.jac A B C):
    sqrt (metric a b c A B C).det=sqrt (a*b-c^2)*D5Flux.jac A B C:=by
  rw [metric_det,sqrt_mul P,sqrt_sq J]

def scale(L gs α:ℝ):ℝ:=angularRP4.real univ*T5 L gs α
theorem true_scale{L gs α r N5:ℝ}(G:0<gs)(A:0<α)(r0:0<r)
    (F:OrientifoldFluxDictionary.measuredFlux gs 1 (L^4) r r0=(2*π)^4*α^2*N5):
    scale L gs α=N5*(L^2/α)/(3*π^2):=by
  have C:L^4=8*π*gs*α^2*N5:=(OrientifoldFluxDictionary.flux_radius G r0 1 (L^4) N5).mp F
  unfold scale T5
  rw [actual_RP4_area,show L^6=L^2*L^4 by ring,C]
  field_simp [G.ne',A.ne',Real.pi_ne_zero]
  <;>ring

def bulkLogShift(L gs α a k ε:ℝ):ℝ:=
    -(∫_:RP4,T5 L gs α*areaShift a k ε ∂angularRP4)+
      ∫_:RP4,T5 L gs α*rimShift a k ε ∂angularRP4
theorem true_logShift(L gs α a k ε:ℝ):
    bulkLogShift L gs α a k ε= -scale L gs α*renormalizedShift a k ε:=by
  unfold bulkLogShift renormalizedShift scale
  simp_rw [integral_const,smul_eq_mul]
  ring
theorem actual_hessian{k ε:ℝ}(K:k≠0)(E:0<ε)(L gs α:ℝ):
    Tendsto (fun a:ℝ↦2*bulkLogShift L gs α a |k| ε/a^2) (𝓝[≠] (0:ℝ))
    (𝓝 (scale L gs α* |k|^3/(1+|k| *ε))) :=by
  have H:=(symbol_log_weight K (scale L gs α)).1 E
  apply H.congr
  intro a
  rw [true_logShift]
  ring

theorem UV_symbol{k:ℝ}(K:k≠0)(L gs α:ℝ):
    Tendsto (fun ε:ℝ↦scale L gs α* |k|^3/(1+|k| *ε)) (𝓝[>] (0:ℝ))
      (𝓝 (scale L gs α* |k|^3)):= (symbol_log_weight K _).2

/-- Classical separated-point coefficient is computed, not a local
contact subtraction at coincident points. -/
theorem actual_displacement{L gs α r N5 s:ℝ}(G:0<gs)(A:0<α)(r0:0<r)(S:s≠0)
    (F:OrientifoldFluxDictionary.measuredFlux gs 1 (L^4) r r0=(2*π)^4*α^2*N5):
    Tendsto (fun η↦scale L gs α*abelKernel η s) (𝓝[>] (0:ℝ))
      (𝓝 (2*N5*(L^2/α)/(π^3*s^4))) :=by
  have H:=(separated_kernel S).const_mul (scale L gs α)
  convert H using 1
  rw [true_scale G A r0 F]
  field_simp [Real.pi_ne_zero,S] <;>ring

def C_D(L gs α:ℝ):ℝ:=6*scale L gs α/π
theorem classical_ratio{L gs α r N5:ℝ}(L0:0<L)(G:0<gs)(A:0<α)(r0:0<r)(N:0<N5)
    (F:OrientifoldFluxDictionary.measuredFlux gs 1 (L^4) r r0=(2*π)^4*α^2*N5):
    C_D L gs α/(N5*(L^2/α))=2/π^3:=by
  rw [C_D,true_scale G A r0 F]
  field_simp [Real.pi_ne_zero,N.ne',L0.ne',A.ne']
  <;>ring
theorem saddle_Ward_strong{n:ℕ}(N:0<n):
    Tendsto (fun μ↦12*saddleB n μ/((n:ℝ)*μ)) atTop (𝓝 (2/π^3)) :=by
  have H:=(response_strong N).const_mul 12
  rw [show (12:ℝ)*(1/(6*π^3))=2/π^3 by ring] at H
  exact H.congr fun μ↦by ring
#print axioms actual_density
#print axioms actual_hessian
#print axioms actual_displacement
#print axioms classical_ratio
#print axioms saddle_Ward_strong
end AdS5CFT4.Localization.OrientifoldRP4Wavy
