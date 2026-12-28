import AdS5CFT4.Gauge.HotShearViscosity
import AdS5CFT4.Gauge.VectorShearMode
import AdS5CFT4.Moduli.D3BoundaryFluid

/-! # Four-dimensional boundary sound from stress conservation and the shear Kubo limit

The neutral equation of state is the actual renormalized Brown–York stress.
Viscosity is the ordered zero-frequency Kubo limit, not a fitted damping rate.
Applying the first-order Landau constitutive *effective theory* gives the sound
polynomial. This is not a proof that all bulk sound-channel poles coincide with
this first-order dispersion relation. -/
noncomputable section
namespace AdS5CFT4.Gauge.Sound
open Matrix Complex Real Filter Set
open AdS5CFT4.Moduli.Black HotShear VectorShear
open scoped BigOperators Topology

/-- Spatial derivative tensor with derivative direction as the first index. -/
def strain (du : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) := du i j+du j i -
  (if i=j then (2/3:ℝ)*(∑a,du a a) else 0)
def plane (grad : Fin 3→ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j=>if i=0 then grad j else 0

theorem longitudinal_strain (g : Fin 3→ℝ) : strain (plane g) 0 0=4/3*g 0 ∧
    strain (plane g) 0 1=g 1 ∧ strain (plane g) 0 2=g 2 ∧ (∑i,strain (plane g) i i)=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [strain,plane,Fin.sum_univ_three] <;> ring

def enthalpy (L H G : ℝ) := energy L H G+pressure L H G
def Dkubo (L H G : ℝ) := viscosity L H G/enthalpy L H G

theorem independent_diffusion_match {L H G : ℝ} (hL : 0<L) (hH : 0<H) (hG : 0<G) :
    Dkubo L H G = diffusion L H ∧ (2/3)*Dkubo L H G=1/(6*π*hawkingT L H) := by
  rw [Dkubo,enthalpy,(equilibrium_identities hL hH).2,viscosity_value hL hH hG,horizon_entropy_exact hL hH]
  unfold diffusion area hawkingT
  constructor <;> field_simp [hL.ne',hH.ne',hG.ne',pi_ne_zero] <;> ring

/-- Fourier equations for (δε, longitudinal momentum density), not velocity. -/
def inverseSound (D k : ℝ) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![s, I*k; I*k/3,s+(4/3:ℂ)*D*k^2]
def denomS (D k : ℝ) (s : ℂ) := s^2+(4/3:ℂ)*D*k^2*s+(k:ℂ)^2/3

theorem dispersion_determinant (D k : ℝ) (s : ℂ) : (inverseSound D k s).det=denomS D k s := by
  simp [inverseSound,denomS,Matrix.det_fin_two]; ring_nf; simp [I_sq]; ring

/-- Energy response to an inhomogeneity in the momentum Ward equation. -/
def forcedEnergy (D k : ℝ) (s : ℂ) := -I*k/denomS D k s
def forcedMomentum (D k : ℝ) (s : ℂ) := s/denomS D k s

theorem forced_Ward (D k : ℝ) {s : ℂ} (nz : denomS D k s≠0) :
    s*forcedEnergy D k s+I*k*forcedMomentum D k s=0 ∧
    I*k/3*forcedEnergy D k s+(s+(4/3:ℂ)*D*k^2)*forcedMomentum D k s=1 := by
  unfold forcedEnergy forcedMomentum
  constructor
  · field_simp;ring
  · field_simp [nz]; unfold denomS; ring_nf; simp [I_sq] <;> ring

def atten (D : ℝ) := (2/3:ℝ)*D
def soundV (D k : ℝ) := √(1/3-(atten D*k)^2)
def rootS (D k σ : ℝ) : ℂ := (-(atten D*k^2):ℝ)+I*(σ*k*soundV D k:ℝ)

theorem sound_factor {D k : ℝ} (under : 0≤1/3-(atten D*k)^2) (s : ℂ) :
    denomS D k s=(s-rootS D k 1)*(s-rootS D k (-1)) := by
  have r := Real.sq_sqrt under
  have z : (soundV D k:ℂ)^2=1/3-((atten D:ℂ)*k)^2 := by
    have e := congrArg Complex.ofReal r
    simpa only [soundV,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_mul] using e
  unfold rootS denomS; push_cast; ring_nf; rw [I_sq]; unfold atten at *; push_cast at *
  linear_combination -(k:ℂ)^2*z

theorem sound_distinct {D k : ℝ} (hk : 0<k) (under : 0<1/3-(atten D*k)^2) :
    rootS D k 1≠rootS D k (-1) := by
  intro eq
  have e := congrArg Complex.im eq
  simp [rootS] at e
  have pos : 0<soundV D k := Real.sqrt_pos.2 under
  nlinarith [mul_pos hk pos]

theorem phase_speed_linear (D : ℝ) : Tendsto (soundV D) (𝓝 0) (𝓝 (1/√3)) := by
  have c : Continuous (soundV D) := by unfold soundV; fun_prop
  have e : soundV D 0=1/√3 := by simp [soundV,Real.sqrt_div (by positivity : (0:ℝ)≤1)]
  exact e ▸ c.tendsto 0

#print axioms independent_diffusion_match
#print axioms dispersion_determinant
#print axioms forced_Ward
#print axioms sound_factor
end AdS5CFT4.Gauge.Sound
