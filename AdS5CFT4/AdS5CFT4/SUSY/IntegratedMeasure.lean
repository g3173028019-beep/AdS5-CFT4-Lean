import AdS5CFT4.SUSY.IntegratedCrossFrame

/-! # True invariant cross-ratio density of the 2222 integrated functional
No crossing of the function being integrated is assumed. The representation
below is obtained by two actual one-dimensional changes of variables. -/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedFrame
open Localization.BoxAngular Localization.BoxParameter BoxPeriod

def dressing (F:ℝ→ℝ→ℝ) (r θ:ℝ) := D r θ/r^2*F (D r θ) (r^2)
def period (F:ℝ→ℝ→ℝ) := ∫ v,∫u,K u v*F u v ∂half ∂half
def square_image : (fun r:ℝ ↦ r^2) '' Ioi 0 = Ioi 0 := by
  ext v
  constructor
  · rintro ⟨r,hr,rfl⟩;change 0<r at hr;exact sq_pos_of_pos hr
  · intro hv;change 0<v at hv;exact ⟨sqrt v,sqrt_pos.mpr hv,sq_sqrt hv.le⟩
theorem square_deriv (x:ℝ)(_:x∈Ioi (0:ℝ)):
    HasDerivWithinAt (fun r:ℝ↦r^2) (2*x) (Ioi 0) x := by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
theorem square_inj : InjOn (fun r:ℝ↦r^2) (Ioi 0) := by
  intro x hx y hy e;change 0<x at hx;change 0<y at hy
  nlinarith only [e,hx,hy,sq_nonneg (x-y)]

theorem area (F:ℝ→ℝ→ℝ) : iTwo (dressing F) = -1/π*period F := by
  have G (r:ℝ)(h:0<r) : (∫θ,r^3*sin θ^2/(D r θ)^2*dressing F r θ ∂angles)=
        r/4 * ∫u,K u (r^2)*F u (r^2) ∂half := by
    rw [←angular h]
    apply setIntegral_congr_fun measurableSet_Ioo;intro θ ht
    change _*dressing F r θ=_;unfold dressing
    field_simp [h.ne',(dpos ht.1 ht.2 r).ne'] <;> ring
  let J:=fun v:ℝ↦∫u,K u v*F u v ∂half
  have L:(∫r in Ioi (0:ℝ),∫θ,r^3*sin θ^2/(D r θ)^2*dressing F r θ ∂angles)=∫r in Ioi (0:ℝ),r/4*J (r^2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun r hr↦G r hr)
  have T : (∫v,J v ∂half)=∫r in Ioi (0:ℝ),(2*r)*J (r^2) := by
    unfold half;conv_lhs => rw [←square_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi square_deriv square_inj]
    apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
    change |2*r| • J (r^2)=_;rw [abs_of_pos (mul_pos zero_lt_two hr),smul_eq_mul]
  change -8/π*_ = -1/π*(∫v,J v ∂half)
  rw [L,T,←integral_const_mul,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro x hx;dsimp;ring

theorem discriminant_inv (u v:ℝ) (v0:v≠0) : disc (u/v) v⁻¹=disc u v/v^2 := by unfold disc;field_simp;ring
theorem K_inv (u v:ℝ) (v0:0<v) : K (u/v) v⁻¹=v^2*K u v := by
  rw [K,K,discriminant_inv u v v0.ne',sqrt_div' _ (sq_nonneg v),sqrt_sq v0.le]
  field_simp [v0.ne'] <;> ring

#print axioms area
end AdS5CFT4.SUSY.IntegratedFrame
