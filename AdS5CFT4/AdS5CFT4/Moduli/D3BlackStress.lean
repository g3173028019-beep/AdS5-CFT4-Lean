import AdS5CFT4.Moduli.D3ThermalMatch

/-! Counterterm-subtracted boundary stress from the actual ingoing
solution. Outward spacelike normal, K_ab=−Γ^r_ab/√F. With that convention
take 8πG T_ab=−K_ab+(K−3/L)h_ab; intrinsic curvature counterterms vanish
on the planar cutoff slice. Final readout rescales covariant stress by
(u/L)². No first-law formula is used to infer the energy or pressure. -/
noncomputable section
namespace AdS5CFT4.Moduli.Black
open Filter Set Ix
open scoped Topology BigOperators

inductive Bx | t | y (i : Fin 3) deriving DecidableEq
def injectB : Bx→Ix | .t => v | .y i => x i
def sum4 (f : Bx→ℝ) := f .t + ∑ i : Fin 3, f (.y i)

def inducedB (L H u : ℝ) (i j : Bx) := metric L u (lapse L H u) (injectB i) (injectB j)

def Bcurv (L H u : ℝ) (i j : Bx) :=
  -(christoffel L (lapse L H) u r (injectB i) (injectB j))/Real.sqrt (lapse L H u)

def Btrace (L H u : ℝ) := sum4 (fun i ↦ Bcurv L H u i i/inducedB L H u i i)

def stressB (L H G u : ℝ) (i j : Bx) :=
  (u/L)^2*(-Bcurv L H u i j+(Btrace L H u-3/L)*inducedB L H u i j)/(8*Real.pi*G)

theorem Bcurv_components {L u : ℝ} (hL : 0<L) (hu : 0<u) (H : ℝ) (i j : Bx) :
    Bcurv L H u i j = match i,j with
      | .t,.t => -(lapse L H u*lapseD L H u/2)/Real.sqrt (lapse L H u)
      | .y a,.y b => if a=b then lapse L H u * u/L^2/Real.sqrt (lapse L H u) else 0
      | _,_ => 0 := by
  rw [Bcurv,christoffel_components hL hu (lapse_derivative L H hu)]
  cases i <;> cases j <;> simp [injectB,symbols]
  split_ifs <;> ring

theorem inducedB_components (L H u : ℝ) (i j : Bx) :
    inducedB L H u i j = match i,j with
      | .t,.t => -lapse L H u
      | .y a,.y b => if a=b then u^2/L^2 else 0
      | _,_ => 0 := by cases i <;> cases j <;> rfl

def wcut (H u : ℝ) := Real.sqrt (1-(H/u)^4)

theorem wcut_pos {H u : ℝ} (hH : 0<H) (hu : H<u) : 0<wcut H u := by
  have hr := hH.trans hu
  have hq : H/u<1 := (div_lt_one hr).mpr hu
  have hp : 0≤H/u := by positivity
  exact Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hp hq (by decide)))

theorem black_cutoff_jet {L H u : ℝ} (hL : 0<L) (hH : 0<H) (hu : H<u) :
    let w := wcut H u
    H^4=u^4*(1-w^2) ∧ lapse L H u=(u/L*w)^2 ∧ Real.sqrt (lapse L H u)=u/L*w ∧
    lapseD L H u=(2*u/L^2)*(2-w^2) := by
  have hr := hH.trans hu
  have hw := wcut_pos hH hu
  have hw2 : (wcut H u)^2=1-(H/u)^4 := Real.sq_sqrt (Real.sqrt_pos.mp hw).le
  have h4 : H^4=u^4*(1-(wcut H u)^2) := by rw [hw2]; field_simp; ring
  have hh : lapse L H u=(u/L*wcut H u)^2 := by unfold lapse; rw [h4]; field_simp; ring
  refine ⟨h4,hh,?_,?_⟩
  · rw [hh,Real.sqrt_sq (by positivity)]
  · unfold lapseD
    rw [h4]
    field_simp
    ring

/-- Counterterms cancel the leading pure-AdS pieces. These finite-cutoff
expressions make the UV limit a genuine continuous limit at w=1. -/
theorem actual_cutoff_stress {L H G u : ℝ} (hL : 0<L) (hH : 0<H) (hG : 0<G) (hu : H<u) :
    let w := wcut H u
    stressB L H G u .t .t = (3*H^4/(8*Real.pi*G*L^5)) * (w^2/(1+w)) ∧
    (∀ i : Fin 3, stressB L H G u (.y i) (.y i) =
      (H^4/(8*Real.pi*G*L^5))*((2-w)/(w*(1+w)))) := by
  have hr := hH.trans hu
  let w := wcut H u
  have hw : 0<w := wcut_pos hH hu
  obtain ⟨h4,hf,hs,hd⟩ := black_cutoff_jet hL hH hu
  change H^4 = u^4*(1-w^2) at h4
  change lapse L H u=(u/L*w)^2 at hf
  change Real.sqrt (lapse L H u)=u/L*w at hs
  change lapseD L H u=(2*u/L^2)*(2-w^2) at hd
  constructor
  · change _ = (3*H^4/(8*Real.pi*G*L^5))*(w^2/(1+w))
    simp only [stressB,Btrace,sum4,Bcurv_components hL hr,inducedB_components,
      ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,hs,hd]
    simp only [hf]
    rw [h4]
    field_simp [show 1+w ≠ 0 by positivity]
    ring
  · intro i
    change _ = (H^4/(8*Real.pi*G*L^5))*((2-w)/(w*(1+w)))
    simp only [stressB,Btrace,sum4,Bcurv_components hL hr,inducedB_components,
      ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,hs,hd]
    simp only [hf]
    rw [h4]
    field_simp [show 1+w ≠ 0 by positivity]
    ring

#print axioms actual_cutoff_stress
end AdS5CFT4.Moduli.Black
