import AdS5CFT4.Moduli.D3IRScalar

/-! Characterize which real exponents solve the contracted charged KG
equation on the actual limiting throat for every z>0 and every horizontal
position, rather than defining the equation by its desired roots. -/
noncomputable section
namespace AdS5CFT4.Moduli.Charge
open Set Filter
open scoped Topology

def realMode (Δ z : ℝ) := z^Δ

theorem mode_second (Δ : ℝ) {z : ℝ} (hz : 0<z) :
    HasDerivAt (deriv (realMode Δ)) (Δ*(Δ-1)*z^(Δ-2)) z := by
  have ev : deriv (realMode Δ) =ᶠ[𝓝 z] (fun t : ℝ ↦ Δ*t^(Δ-1)) := by
    filter_upwards [eventually_gt_nhds hz] with t ht
    exact (Real.hasDerivAt_rpow_const (p:=Δ) (Or.inl ht.ne')).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ ev
  have h := (Real.hasDerivAt_rpow_const (p:=Δ-1) (Or.inl hz.ne')).const_mul Δ
  apply h.congr_deriv
  rw [show Δ-1-1=Δ-2 by ring]; ring

def actualPower (L H a q M2 : ℝ) (k : Fin 3→ℝ) (Δ : ℝ) : Prop :=
  ∀ z>0,∀x,irKG L H a q M2 k x (realMode Δ) z=0

def BFdisc (L H q M2 : ℝ) (k : Fin 3→ℝ) := 1/4+ellSq L*effectiveM2 L H M2 k-q^2/6

theorem true_indicial_iff {L H a : ℝ} (hL : 0<L) (hH : 0<H) (ext : a^2*L^2=6*H^6)
    (q M2 : ℝ) (k : Fin 3→ℝ) (Δ : ℝ) :
    actualPower L H a q M2 k Δ ↔ (Δ-1/2)^2=BFdisc L H q M2 k := by
  have e := universal_IR_field hL hH ext
  have hf (z : ℝ) (hz : 0<z) (x : Fin 3→ℝ) :
      irKG L H a q M2 k x (realMode Δ) z =
       ((((Δ-1/2)^2-BFdisc L H q M2 k)*(z^Δ)*spatialWave k x/ellSq L:ℝ):ℂ) := by
    rw [irKG_static hL hH hz a q M2 k x _ (mode_second Δ hz).differentiableAt,(mode_second Δ hz).deriv,
      Real.rpow_sub hz,Real.rpow_two,realMode]
    congr 1
    unfold BFdisc
    rw [mul_pow,e]
    field_simp [hz.ne']
    ring
  constructor
  · intro h
    have g := h 1 (by norm_num) (fun _ ↦ 0)
    rw [hf 1 (by norm_num)] at g
    have hs : spatialWave k (fun _ ↦ 0)=1 := by simp [spatialWave]
    have he : ellSq L≠0 := by unfold ellSq; positivity
    have gr : (((Δ-1/2)^2-BFdisc L H q M2 k)*((1:ℝ)^Δ)*spatialWave k (fun _ ↦ 0)/ellSq L)=0 := by exact_mod_cast g
    simpa [hs,he,sub_eq_zero] using gr
  · intro h z hz x
    rw [hf z hz x,h,sub_self,zero_mul,zero_mul,zero_div,Complex.ofReal_zero]

/-- Real solutions exist exactly when the near-horizon charged BF
bound holds. At equality, the real indicial root is exactly one-half. -/
theorem real_indices {L H a : ℝ} (hL : 0<L) (hH : 0<H) (ext : a^2*L^2=6*H^6)
    (q M2 : ℝ) (k : Fin 3→ℝ) :
    ((∃ Δ,actualPower L H a q M2 k Δ) ↔ 0≤BFdisc L H q M2 k) ∧
    (∀ Δ,actualPower L H a q M2 k Δ ↔ 0≤BFdisc L H q M2 k ∧
      (Δ=1/2+Real.sqrt (BFdisc L H q M2 k) ∨ Δ=1/2-Real.sqrt (BFdisc L H q M2 k))) := by
  let B := BFdisc L H q M2 k
  have f := true_indicial_iff hL hH ext q M2 k
  constructor
  · constructor
    · rintro ⟨Δ,h⟩; rw [←(f Δ).mp h]; positivity
    · intro h; exact ⟨1/2+Real.sqrt B,(f _).mpr (by simpa [B] using Real.sq_sqrt h)⟩
  · intro Δ; rw [f]
    change (Δ-1/2)^2=B ↔ 0≤B ∧ (Δ=1/2+Real.sqrt B ∨ Δ=1/2-Real.sqrt B)
    constructor
    · intro eq
      have hB : 0≤B := eq ▸ sq_nonneg _
      have hi := Real.sq_sqrt hB
      have zero : (Δ-1/2-Real.sqrt B)*(Δ-1/2+Real.sqrt B)=0 := by nlinarith
      refine ⟨hB,?_⟩
      rcases mul_eq_zero.mp zero with h|h
      · left; linarith
      · right; linarith
    · rintro ⟨h,(rfl|rfl)⟩ <;> nlinarith [Real.sq_sqrt h]

#print axioms true_indicial_iff
#print axioms real_indices
end AdS5CFT4.Moduli.Charge
