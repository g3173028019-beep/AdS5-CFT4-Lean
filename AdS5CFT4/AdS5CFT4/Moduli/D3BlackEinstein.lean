import AdS5CFT4.Moduli.D3BlackRicci

/-! Solve, not just fit, the uncharged homogeneous Einstein branch in
ingoing areal gauge with flat three-dimensional horizons. -/
noncomputable section
namespace AdS5CFT4.Moduli.Black
open Ix Set Filter
open scoped Topology

def lapse (L H u : ℝ) : ℝ := (u^2-H^4/u^2)/L^2
def lapseD (L H u : ℝ) : ℝ := (2*u+2*H^4/u^3)/L^2
def lapseDD (L H u : ℝ) : ℝ := (2-6*H^4/u^4)/L^2

theorem lapse_derivative (L H : ℝ) {u : ℝ} (hu : 0<u) :
    HasDerivAt (lapse L H) (lapseD L H u) u := by
  have d := ((((hasDerivAt_id u).pow 2).sub ((hasDerivAt_const u (H^4)).div
    ((hasDerivAt_id u).pow 2) (by simpa using pow_ne_zero 2 hu.ne'))).div_const (L^2))
  apply d.congr_deriv
  simp [lapseD,Pi.pow_apply]
  field_simp
  <;> ring

theorem lapse_second (L H : ℝ) {u : ℝ} (hu : 0<u) :
    HasDerivAt (lapseD L H) (lapseDD L H u) u := by
  have d := ((((hasDerivAt_id u).const_mul 2).add ((hasDerivAt_const u (2*H^4)).div
    ((hasDerivAt_id u).pow 3) (by simpa using pow_ne_zero 3 hu.ne'))).div_const (L^2))
  apply d.congr_deriv
  simp [lapseDD,Pi.pow_apply]
  field_simp
  <;> ring

theorem black_membrane_Einstein {L u : ℝ} (hL : 0<L) (hu : 0<u) (H : ℝ) (i j : Ix) :
    ricci L (lapse L H) u i j = (-4/L^2)*metric L u (lapse L H u) i j := by
  rw [genuine_ricci hL hu (fun _ ht ↦ lapse_derivative L H ht) (lapse_second L H hu)]
  cases i <;> cases j <;> simp [ricciComp,metric,lapse,lapseD,lapseDD, mul_ite]
  all_goals try split_ifs
  all_goals field_simp [hL.ne',hu.ne'] <;> ring

/-- Exterior uniqueness within the specified areal-gauge ansatz. One
spatial Einstein component already fixes the integration constant at the
horizon. No relation of the form F=1−(z/z_h)⁴ is imposed. -/
theorem uniquely_black_membrane {L H : ℝ} (hL : 0<L) (hH : 0<H)
    (F D DD : ℝ→ℝ) (d : ∀u>0, HasDerivAt F (D u) u) (d2 : ∀u>0,HasDerivAt D (DD u) u)
    (horizon : F H=0) (sx : ∀u>0, ricci L F u (x 0) (x 0) =
      (-4/L^2)*metric L u (F u) (x 0) (x 0)) {u : ℝ} (hu : 0<u) : F u=lapse L H u := by
  let mass := fun u ↦ u^2*F u-u^4/L^2
  have constant (t : ℝ) (ht : 0<t) : HasDerivAt mass 0 t := by
    have he := sx _ ht
    rw [genuine_ricci hL ht d (d2 t ht)] at he
    simp [ricciComp,metric] at he
    field_simp [hL.ne'] at he
    have hd := ((((hasDerivAt_id t).pow 2).mul (d t ht)).sub
      (((hasDerivAt_id t).pow 4).div_const (L^2)))
    apply hd.congr_deriv
    simp [Pi.pow_apply]
    field_simp [hL.ne']
    linear_combination -t*he
  have hm : EqOn mass (fun _ : ℝ ↦ mass H) (Ioi 0) := isOpen_Ioi.eqOn_of_deriv_eq
    isPreconnected_Ioi (fun t ht ↦ (constant t ht).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun t ht ↦ by rw [(constant t ht).deriv,deriv_const])
    (show H∈Ioi 0 from hH) rfl
  have he := hm hu
  change u^2*F u-u^4/L^2=H^2*F H-H^4/L^2 at he
  rw [horizon,mul_zero,zero_sub] at he
  unfold lapse
  field_simp [hL.ne',hu.ne'] at he ⊢
  linear_combination he

theorem horizon_data {L H : ℝ} (hL : 0<L) (hH : 0<H) :
    lapse L H H=0 ∧ deriv (lapse L H) H = 4*H/L^2 ∧
    (∀ k : Ix, christoffel L (lapse L H) H k v v =
      if k=v then 2*H/L^2 else 0) := by
  have f : lapse L H H = 0 := by unfold lapse; field_simp; ring
  have fd : lapseD L H H = 4*H/L^2 := by unfold lapseD; field_simp; ring
  refine ⟨f, (lapse_derivative L H hH).deriv.trans fd,?_⟩
  intro k
  rw [christoffel_components hL hH (lapse_derivative L H hH),f,fd]
  cases k <;> simp [symbols] <;> ring

#print axioms black_membrane_Einstein
#print axioms uniquely_black_membrane
#print axioms horizon_data
end AdS5CFT4.Moduli.Black
