import AdS5CFT4.Moduli.D3ChargedSolution
import AdS5CFT4.Moduli.D3BlackStress

/-! The canonical energy and pressure come from the outward extrinsic
curvature of the *charged* metric, not the integrated first law. The
charge term survives at finite cutoff but vanishes in the boundary
stress. The charge density is independently obtained from Maxwell flux. -/
noncomputable section
namespace AdS5CFT4.Moduli.Charge
open Black Black.Ix Filter Set
open scoped BigOperators Topology

def induced (L : ℝ) (f : ℝ→ℝ) (u : ℝ) (a b : Bx) := metric L u (f u) (injectB a) (injectB b)
def Kcut (L : ℝ) (f : ℝ→ℝ) (u : ℝ) (a b : Bx) :=
  -christoffel L f u r (injectB a) (injectB b)/Real.sqrt (f u)
def chargedBY (L G : ℝ) (f : ℝ→ℝ) (u : ℝ) (a b : Bx) :=
  (u/L)^2/(8*Real.pi*G)*(-Kcut L f u a b+
    (sum4 (fun i ↦ Kcut L f u i i/induced L f u i i)-3/L)*induced L f u a b)

def wUV (L m a t : ℝ) := Real.sqrt (1-m*L^2*t^4+a^2*L^2*t^6/3)
def removedMass (m a t : ℝ) := m-a^2*t^2/3

theorem cutoff_readout {L G u m a : ℝ} (hL : 0<L) (hG : 0<G) (hu : 0<u)
    (positive : 0<1-m*L^2*(u⁻¹)^4+a^2*L^2*(u⁻¹)^6/3) (i : Fin 3) :
    let w := wUV L m a u⁻¹
    chargedBY L G (blackF L m a) u .t .t =
       3/(8*Real.pi*G*L^3)*removedMass m a u⁻¹*w^2/(1+w) ∧
    chargedBY L G (blackF L m a) u (.y i) (.y i) =
       1/(8*Real.pi*G*L^3)*(removedMass m a u⁻¹*(2-w)/(w*(1+w))-a^2*(u⁻¹)^2/(3*w)) := by
  let w := wUV L m a u⁻¹
  have hp : 0<w := Real.sqrt_pos.mpr positive
  have hs : w^2=1-m*L^2*(u⁻¹)^4+a^2*L^2*(u⁻¹)^6/3 := Real.sq_sqrt positive.le
  have hF : blackF L m a u=(u/L*w)^2 := by rw [mul_pow,hs]; unfold blackF; field_simp <;> ring
  have hjet : jetF L m a u=2*u/L^2*(2-w^2-a^2*L^2*(u⁻¹)^6/3) := by
    rw [hs]; unfold jetF; field_simp <;> ring
  have hm : removedMass m a u⁻¹=u^4/L^2*(1-w^2) := by
    rw [hs]; unfold removedMass; field_simp <;> ring
  have hin := christoffel_components hL hu (blackF_jet L m a hu)
  change _ = 3/(8*Real.pi*G*L^3)*removedMass m a u⁻¹*w^2/(1+w) ∧
    _ = 1/(8*Real.pi*G*L^3)*(removedMass m a u⁻¹*(2-w)/(w*(1+w))-a^2*(u⁻¹)^2/(3*w))
  constructor <;>
    simp only [chargedBY,Kcut,induced,injectB,sum4,hin,symbols,metric,ite_true,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,hF,hjet,hm,Real.sqrt_sq (by positivity : 0≤u/L*w)]
  all_goals field_simp [hp.ne',show 1+w≠0 by positivity] <;> ring

theorem charged_BY_UV {L G : ℝ} (hL : 0<L) (hG : 0<G) (m a : ℝ) (i : Fin 3) :
    Tendsto (fun u ↦ chargedBY L G (blackF L m a) u .t .t) atTop (𝓝 (3*m/(16*Real.pi*G*L^3))) ∧
    Tendsto (fun u ↦ chargedBY L G (blackF L m a) u (.y i) (.y i)) atTop (𝓝 (m/(16*Real.pi*G*L^3))) := by
  have w0 : wUV L m a 0=1 := by simp [wUV]
  have h : ContinuousAt (fun t : ℝ ↦ 1-m*L^2*t^4+a^2*L^2*t^6/3) 0 := by fun_prop
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), 0<1-m*L^2*t^4+a^2*L^2*t^6/3 := h (Ioi_mem_nhds (show (0:ℝ)<1-m*L^2*(0:ℝ)^4+a^2*L^2*(0:ℝ)^6/3 by norm_num))
  have hw : Continuous (wUV L m a) := by unfold wUV; fun_prop
  have hR : Continuous (removedMass m a) := by unfold removedMass; fun_prop
  have hi : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  let ene := fun t : ℝ ↦ 3/(8*Real.pi*G*L^3)*removedMass m a t*(wUV L m a t)^2/(1+wUV L m a t)
  let pres := fun t : ℝ ↦ 1/(8*Real.pi*G*L^3)*(removedMass m a t*(2-wUV L m a t)/
    (wUV L m a t*(1+wUV L m a t))-a^2*t^2/(3*wUV L m a t))
  have cen : ContinuousAt ene 0 := by unfold ene; fun_prop (disch := simp [w0])
  have cpr : ContinuousAt pres 0 := by unfold pres; fun_prop (disch := simp [w0])
  have v1 : ene 0=3*m/(16*Real.pi*G*L^3) := by simp [ene,removedMass,w0]; ring
  have v2 : pres 0=m/(16*Real.pi*G*L^3) := by simp [pres,removedMass,w0]; ring
  rw [←v1,←v2]
  constructor
  · apply (cen.tendsto.comp hi).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),hi.eventually hpos] with u hu hp
    exact (cutoff_readout hL hG hu hp i).1.symm
  · apply (cpr.tendsto.comp hi).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),hi.eventually hpos] with u hu hp
    exact (cutoff_readout hL hG hu hp i).2.symm

#print axioms charged_BY_UV
end AdS5CFT4.Moduli.Charge
