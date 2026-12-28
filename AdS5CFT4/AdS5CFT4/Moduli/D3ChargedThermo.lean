import AdS5CFT4.Moduli.D3ChargedBoundary
import AdS5CFT4.Moduli.D3ChargedUniqueness

/-! Temperature from the nonaffinity of the normalized boundary-time
Killing generator; chemical potential from a regular horizon gauge.
To express dimension-one R chemical potential we take A_R=A/L, so its
conjugate density is L times the canonical 5d electric flux. Independent
BY, Gauss, area and surface-gravity readouts obey the same first law. -/
noncomputable section
namespace AdS5CFT4.Moduli.Charge
open Black Black.Ix Filter Set
open scoped Topology

def Tcharged (L H a : ℝ) := (4*H/L^2-2*a^2/(3*H^5))/(4*Real.pi)
def chemR (L H a : ℝ) := a/(L*H^2)
def rhoR (L G a : ℝ) := a/(8*Real.pi*G*L^2)
def energyR (L G H a : ℝ) := 3*horizonM L H a/(16*Real.pi*G*L^3)
def pressR (L G H a : ℝ) := horizonM L H a/(16*Real.pi*G*L^3)

theorem horizon_readout {L H u : ℝ} (hL : 0<L) (hH : 0<H) (hu : 0<u) (a G : ℝ) :
    (∀ k : Ix, christoffel L (blackF L (horizonM L H a) a) H k v v =
      if k=v then 2*Real.pi*Tcharged L H a else 0) ∧
    Tendsto (fun t ↦ (phi H a t-phi H a H)/L) atTop (𝓝 (chemR L H a)) ∧
    L*current L G (blackF L (horizonM L H a) a) (phi H a) u=rhoR L G a := by
  obtain ⟨h0,ha,hd⟩ := charged_horizon hL hH a
  rw [(blackF_jet L (horizonM L H a) a hH).deriv] at hd
  refine ⟨?_,?_,?_⟩
  · intro k
    rw [christoffel_components hL hH (blackF_jet L (horizonM L H a) a hH),h0,hd]
    cases k <;> simp [symbols,Tcharged] <;> field_simp <;> ring
  · have hs := (tendsto_const_nhds (x:=a)).div_atTop
        (tendsto_pow_atTop (show 2≠0 by decide) : Tendsto (fun t : ℝ ↦ t^2) atTop atTop)
    convert ((tendsto_const_nhds (x:=a/H^2)).sub hs).div_const L using 2
    · simp [phi]
    · unfold chemR; ring
  · rw [(Maxwell_and_flux hL hu H a G _).2]
    unfold rhoR
    field_simp <;> ring

theorem temperature_range {L H : ℝ} (hL : 0<L) (hH : 0<H) (a : ℝ) :
    (0<Tcharged L H a ↔ a^2*L^2<6*H^6) ∧
    (Tcharged L H a=0 ↔ a^2*L^2=6*H^6) := by
  have e : Tcharged L H a=(6*H^6-a^2*L^2)/(6*Real.pi*L^2*H^5) := by
    unfold Tcharged; field_simp; ring
  rw [e]
  have hp : 0<6*Real.pi*L^2*H^5 := by positivity
  constructor
  · rw [div_pos_iff_of_pos_right hp,sub_pos]
  · rw [div_eq_zero_iff,or_iff_left hp.ne',sub_eq_zero,eq_comm]

theorem enthalpy {L H : ℝ} (hL : 0<L) (hH : 0<H) (G a : ℝ) :
    energyR L G H a=3*pressR L G H a ∧
    energyR L G H a+pressR L G H a=
      Tcharged L H a*horizonEntropy L H G+chemR L H a*rhoR L G a := by
  rw [horizon_entropy_exact hL hH]
  unfold energyR pressR horizonM Tcharged chemR rhoR
  constructor <;> field_simp <;> ring

/-- Along every differentiable two-parameter variation of the independent
horizon position and electric flux: dϵ=T ds+μ_R dρ_R. -/
theorem charged_first_law {L G t : ℝ} (hL : 0<L) (hG : 0<G) {H a : ℝ→ℝ} {v e : ℝ}
    (hH : 0<H t) (dH : HasDerivAt H v t) (da : HasDerivAt a e t) :
    deriv (fun s ↦ energyR L G (H s) (a s)) t =
      Tcharged L (H t) (a t)*deriv (fun s ↦ horizonEntropy L (H s) G) t +
      chemR L (H t) (a t)*deriv (fun s ↦ rhoR L G (a s)) t := by
  have eq : (fun s ↦ horizonEntropy L (H s) G) =ᶠ[𝓝 t] (fun s ↦ (H s/L)^3/(4*G)) := by
    filter_upwards [show ∀ᶠ s in 𝓝 t,0<H s from dH.continuousAt (Ioi_mem_nhds hH)] with s hs
    exact horizon_entropy_exact hL hs G
  rw [eq.deriv_eq]
  have ds := (((dH.div_const L).pow 3).div_const (4*G))
  have dr := da.div_const (8*Real.pi*G*L^2)
  have dmass := ((dH.pow 4).div_const (L^2)).add ((da.pow 2).div ((dH.pow 2).const_mul 3)
    (by change 3*(H t)^2≠0; positivity))
  have de := (dmass.const_mul 3).div_const (16*Real.pi*G*L^3)
  have es : HasDerivAt (fun s ↦ (H s/L)^3/(4*G)) _ t := ds
  have er : HasDerivAt (fun s ↦ rhoR L G (a s)) _ t := dr
  have ee : HasDerivAt (fun s ↦ energyR L G (H s) (a s)) _ t := de
  rw [es.deriv,er.deriv,ee.deriv]
  simp [Pi.pow_apply,Pi.div_apply,Tcharged,chemR]
  field_simp [hL.ne',hG.ne',hH.ne',Real.pi_ne_zero]
  <;> ring

#print axioms horizon_readout
#print axioms charged_first_law
end AdS5CFT4.Moduli.Charge
