import AdS5CFT4.Moduli.D3MovingEMPlane

/-! Actual Gauss constraint and transverse plane-mode principal
stationarity from the DBI gauge derivative Hessian. Gauge freedom
removes temporal amplitude for ω≠0. The remaining nonzero physical
amplitudes are precisely two transverse polarizations on the same
cone as the six scalar fluctuations. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Real Finset
open scoped BigOperators

def stationaryEM(T H v κ ω:ℝ)(k:V3)(t:ℝ)(a:V3):Prop:=
    ∀(u:ℝ) (b:V3),HasDerivAt (fun ε=>emQuad T H v κ (planeF ω k (t+ε*u) (fun i=>a i+ε*b i))) 0 0

theorem temporal_gauge (ω:ℝ)(hn:ω≠0)(k:V3)(t:ℝ)(a:V3):
    planeF ω k t a=planeF ω k 0 (fun i=>a i-k i*t/ω):=by
  have G:=plane_gauge_invariant ω k t (-t/ω) a
  rw [show t+ω*(-t/ω)=0 by field_simp [hn] <;>ring] at G
  rw [←G]
  congr 1
  funext i
  ring

theorem stationary_amp_iff {T H v κ:ℝ}(Tp:0<T)(sp:0<slowFactor H v)(κn:κ≠0)
    (ω:ℝ)(k:V3)(t:ℝ)(a:V3):
    stationaryEM T H v κ ω k t a↔∀u b,planeVar (slowFactor H v) ω k t a u b=0:=by
  have P:0<T*κ^2/sqrt (slowFactor H v):=div_pos (mul_pos Tp (sq_pos_of_ne_zero κn)) (sqrt_pos.mpr sp)
  constructor
  · intro E u b
    have J:=(actual_em_plane_jet T H v κ ω k t u a b).unique (E u b)
    exact (mul_eq_zero.mp J).resolve_left P.ne'
  · intro E u b
    have J:=actual_em_plane_jet T H v κ ω k t u a b
    rw [E u b,mul_zero] at J
    exact J

theorem common_photon_cone {T H v κ ω:ℝ}(Tp:0<T)(sp:0<slowFactor H v)(κn:κ≠0)(ωn:ω≠0)
    (k:V3)(a:V3)(an:a≠0):
    stationaryEM T H v κ ω k 0 a↔dot3 k a=0 ∧ ω^2=slowFactor H v*norm3 k:=by
  rw [stationary_amp_iff Tp sp κn]
  constructor
  · intro Hs
    have G:=Hs 1 0
    unfold planeVar gaussRow waveRow dot3 at G
    simp at G
    have Q:dot3 k a=0:=by
      unfold dot3
      apply G.resolve_left ωn
    have E:=Hs 0 a
    unfold planeVar gaussRow waveRow at E
    rw [Q] at E
    simp only [mul_zero,sub_zero,zero_mul,zero_add,add_zero] at E
    have D:(ω^2-slowFactor H v*norm3 k)*norm3 a=0:=by
      unfold norm3 dot3 at *
      linear_combination E
    exact ⟨Q,sub_eq_zero.mp ((mul_eq_zero.mp D).resolve_right (norm3_pos a an).ne')⟩
  · rintro ⟨Q,E⟩ u b
    unfold planeVar gaussRow waveRow
    rw [Q,E]
    simp [dot3]

def momentumContract(k:V3):V3→ₗ[ℝ] ℝ where
  toFun:=dot3 k
  map_add' a b:=by unfold dot3;simp [Pi.add_apply];ring
  map_smul' c a:=by unfold dot3;simp [Pi.smul_apply,smul_eq_mul];ring

theorem two_transverse_photons (k:V3)(kn:k≠0):
    Module.finrank ℝ (LinearMap.ker (momentumContract k))=2:=by
  have P:=norm3_pos k kn
  have S:Function.Surjective (momentumContract k):=by
    intro r
    refine ⟨fun i=>r/norm3 k*k i,?_⟩
    change dot3 k (fun i=>r/norm3 k*k i)=r
    have E:dot3 k (fun i=>r/norm3 k*k i)=r/norm3 k*norm3 k:=by unfold norm3 dot3;ring
    rw [E,div_mul_cancel₀ _ P.ne']
  have J:=(momentumContract k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr S,finrank_top,Module.finrank_self] at J
  have D:Module.finrank ℝ V3=3:=by simp [V3,Module.finrank_pi]
  omega

theorem same_scalar_photon_fixed_momentum {T H v κ ω:ℝ}(Tp:0<T)(sp:0<slowFactor H v)(κn:κ≠0)(ωn:ω≠0)
    (k:V3)(a:V3)(an:a≠0)(A:Fin 6→ℝ)(An:A≠0):
    stationaryEM T H v κ ω k 0 a↔dot3 k a=0 ∧ kineticQuad T H v (planeGradient ω k A)=0:=by
  rw [common_photon_cone Tp sp κn ωn k a an,common_actual_scalar_cone Tp sp ω k A An]
  have Q:norm3 k=spatialMomentum k:=by unfold norm3 dot3 spatialMomentum;ring
  rw [Q]

#print axioms stationary_amp_iff
#print axioms common_photon_cone
#print axioms two_transverse_photons
#print axioms same_scalar_photon_fixed_momentum
end AdS5CFT4.Moduli.MovingScalar
