import AdS5CFT4.Localization.SurfaceBubbleStringLength
/-! Renormalized length in the string action. -/
noncomputable section
open Real Set MeasureTheory
namespace AdS5CFT4.Localization.SurfaceBubbleString

def wrappedArea(h:ℝ → ℝ)(V:ℝ → Fin 3 → ℝ)(η:ℝ → ℝ)(u:ℝ → Fin 3 → ℝ):ℝ:=
    ∫s in (0:ℝ)..1,∫τ in (0:ℝ)..(2*π),sqrt ((pull (h s) (V s) (η s) (u s)).det)

theorem area_actual(h:ℝ → ℝ)(V:ℝ → Fin 3 → ℝ)(η:ℝ → ℝ)(u:ℝ → Fin 3 → ℝ)(H:∀s,0 < h s):
    wrappedArea h V η u=2*π*length u:=by
  unfold wrappedArea length
  have E (s:ℝ) : sqrt ((pull (h s) (V s) (η s) (u s)).det) = speed (u s) := by rw [actual_det _ _ _ _ (H s),speed]
  simp_rw [E]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]

def actualAction(lam:ℝ)(h:ℝ → ℝ)(V:ℝ → Fin 3 → ℝ)(η:ℝ → ℝ)(u:ℝ → Fin 3 → ℝ):ℝ:=
    sqrt lam/(2*π)*wrappedArea h V η u

theorem action_actual(lam:ℝ)(h:ℝ → ℝ)(V:ℝ → Fin 3 → ℝ)(η:ℝ → ℝ)(u:ℝ → Fin 3 → ℝ)(H:∀s,0 < h s):
    actualAction lam h V η u=sqrt lam*length u:=by
  rw [actualAction,area_actual h V η u H]
  field_simp [pi_ne_zero] <;>ring

theorem actual_calibration(lam:ℝ)(h:ℝ → ℝ)(V:ℝ → Fin 3 → ℝ)(η:ℝ → ℝ)(p u:ℝ → Fin 3 → ℝ)
    (H:∀s,0 < h s)(C:Continuous u)
    (D:∀t∈Icc (0:ℝ) 1,∀i:Fin 3,HasDerivAt (fun s=>p s i) (u t i) t):
    sqrt lam*speed (displacement (p 0) (p 1)) ≤ actualAction lam h V η u:=by
  rw [action_actual lam h V η u H]
  exact mul_le_mul_of_nonneg_left (actual_minimum p u C D) (sqrt_nonneg _)

#print axioms area_actual
#print axioms action_actual
#print axioms actual_calibration
end AdS5CFT4.Localization.SurfaceBubbleString
