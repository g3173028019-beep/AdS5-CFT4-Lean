import AdS5CFT4.Localization.D5Flux

/-! # Unique stable wrapped latitude at fixed F1 fraction
Global, not merely stationary, in the class of fixed-latitude probes.
The electric field is cos θ on the physical interior solution. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.D5Flux

def charge (ν : ℝ) := 3*π/2*ν
def fraction (θ : ℝ) := (θ-sin θ*cos θ)/π

theorem balance_fraction (θ : ℝ) : balance θ=charge (fraction θ) := by
  unfold balance charge fraction;field_simp

theorem balance_strict : StrictMonoOn balance (Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun x _ ↦ (balance_deriv x).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(balance_deriv x).deriv]
  exact mul_pos (by norm_num) (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2))

theorem latitude_unique {ν : ℝ} (hν : ν∈Icc (0:ℝ) 1) :
    ∃! θ, θ∈Icc (0:ℝ) π ∧ balance θ=charge ν := by
  have hq : charge ν ∈ Icc (balance 0) (balance π) := by
    simp only [balance,charge,sin_zero,sin_pi,zero_mul,sub_zero,mul_zero]
    constructor
    · positivity [hν.1]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hν.2) pi_pos.le]
  obtain ⟨θ,hθ,e⟩ := intermediate_value_Icc pi_pos.le (show ContinuousOn balance (Icc 0 π) by unfold balance;fun_prop) hq
  exact ⟨θ,⟨hθ,e⟩,fun b hb ↦ balance_strict.injOn hb.1 hθ (hb.2.trans e.symm)⟩

theorem saddle_tension {θ : ℝ} (hθ : θ∈Icc (0:ℝ) π) :
    tension θ (balance θ)=(sin θ)^3 := by
  have hs := sin_nonneg_of_mem_Icc hθ
  have id : energySq θ (balance θ)=((sin θ)^3)^2 := by
    unfold energySq potential
    linear_combination (norm:=ring_nf) (sin θ)^6*(sin_sq_add_cos_sq θ)
  rw [tension,id,sqrt_sq (pow_nonneg hs _)]

theorem saddle_field {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) π) : field θ (balance θ)=cos θ := by
  rw [field,saddle_tension (Ioo_subset_Icc_self hθ),potential]
  field_simp [(sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'];ring

theorem strict_minimum {θ b : ℝ} (hθ : θ∈Icc (0:ℝ) π) (hb : b∈Icc (0:ℝ) π) (hne : b≠θ) :
    tension θ (balance θ)<tension b (balance θ) := by
  apply sqrt_lt_sqrt (energy_nonneg ..)
  have C : Continuous (fun x ↦ energySq x (balance θ)) := by unfold energySq potential balance;fun_prop
  rcases lt_or_gt_of_ne hne with h|h
  · have fall : StrictAntiOn (fun x ↦ energySq x (balance θ)) (Icc 0 θ) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ..) C.continuousOn
      intro x hx;rw [interior_Icc] at hx
      rw [(energy_deriv ..).deriv]
      have hs := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_le hθ.2)
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (balance_strict ⟨hx.1.le,hx.2.le.trans hθ.2⟩ hθ hx.2))
    exact fall ⟨hb.1,h.le⟩ ⟨hθ.1,le_rfl⟩ h
  · have rise : StrictMonoOn (fun x ↦ energySq x (balance θ)) (Icc θ π) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..) C.continuousOn
      intro x hx;rw [interior_Icc] at hx
      rw [(energy_deriv ..).deriv]
      have hs := sin_pos_of_pos_of_lt_pi (hθ.1.trans_lt hx.1) hx.2
      exact mul_pos (by positivity) (sub_pos.mpr (balance_strict hθ ⟨hθ.1.trans hx.1.le,hx.2.le⟩ hx.1))
    exact rise ⟨le_rfl,hθ.2⟩ ⟨h.le,hb.2⟩ h

theorem complement (θ : ℝ) : fraction (π-θ)=1-fraction θ := by
  rw [fraction,fraction,sin_pi_sub,cos_pi_sub];field_simp;ring

#print axioms latitude_unique
#print axioms strict_minimum
end AdS5CFT4.Localization.D5Flux
