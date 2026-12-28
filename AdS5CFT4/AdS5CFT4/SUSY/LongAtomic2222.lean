import AdS5CFT4.SUSY.ReducedSuperCasimir
import AdS5CFT4.SUSY.BlockOPELimit
import AdS5CFT4.Protected.StressTensorTwistedWard

/-! # N=4 stress-multiplet four-point function: actual long atomic partial wave
Take as representation input the 2222 singlet-long branching prescription,
not the existence of a physical state or its OPE coefficient. The explicit
reduced wave is u⁻² times the bosonic Δ+4 block. We derive its reduced
Casimir and show its Ward-dressed contribution vanishes on the protected
twist. Unit angular normalization is used; the convention of Beem et al.
(1612.02363, eq. 2.25) multiplies spin ℓ by (−1/2)^ℓ. -/
noncomputable section
namespace AdS5CFT4.SUSY.Long2222
open AdS5CFT4.SUSY.Blocks
open AdS5CFT4.Protected
open Filter
open scoped Topology ENNReal

def atomic (Δ:ℂ) (ℓ:ℕ) (x y:ℂ) := dolanOsborn 0 0 (Δ+4) ℓ x y/(x*y)^2

theorem undress (Δ:ℂ) (ℓ:ℕ) {x y:ℂ} (nx:x≠0) (ny:y≠0) :
    (x*y)^2*atomic Δ ℓ x y=dolanOsborn 0 0 (Δ+4) ℓ x y := by
  unfold atomic; exact mul_div_cancel₀ _ (pow_ne_zero _ (mul_ne_zero nx ny))

theorem atomic_symmetric (Δ:ℂ) (ℓ:ℕ) (x y:ℂ) : atomic Δ ℓ x y=atomic Δ ℓ y x := by
  unfold atomic dolanOsborn; rw [symmetric_block _ _ x y,mul_comm x y]

theorem lower_params {Δ:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<Δ) :
    Regular (2*high ((Δ:ℂ)+4) ℓ) ∧ Regular (2*low ((Δ:ℂ)+4) ℓ) := by
  constructor <;> intro n hn <;> apply_fun Complex.re at hn <;>
    simp [high,low,div_eq_mul_inv,Complex.mul_re,Complex.add_re,Complex.sub_re] at hn <;>
    linarith [show 0≤(ℓ:ℝ) by positivity,show 0≤(n:ℝ) by positivity]

private theorem atomic_x {Δ:ℂ} {ℓ:ℕ} {x y:ℂ} (ne:x≠y) (X:InPatch x) (ny:y≠0)
    (h:Regular (2*high (Δ+4) ℓ)) (l:Regular (2*low (Δ+4) ℓ)) :
    AnalyticAt ℂ (fun t ↦ atomic Δ ℓ t y) x := by
  have f:=seed_analytic 0 0 _ h X
  have g:=seed_analytic 0 0 _ l X
  have N : AnalyticAt ℂ (fun t ↦ dolanOsborn 0 0 (Δ+4) ℓ t y) x := analytic_block_x ne f g
  have D : AnalyticAt ℂ (fun t:ℂ ↦ (t*y)^2) x := by fun_prop
  exact N.div D (pow_ne_zero _ (mul_ne_zero (Complex.slitPlane_ne_zero X.2) ny))

/-- The explicit twisted Casimir, including all first-order shifts, has
eigenvalue Δ(Δ+4)+ℓ(ℓ+2). The physical long bound suffices; no chosen ODE
or formal-series recurrence remains a premise. -/
theorem atomic_C2 {Δ:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<Δ) {x y:ℂ}
    (ne:x≠y) (X:InPatch x) (Y:InPatch y) :
    reducedC2 (atomic Δ ℓ) x y= ((Δ:ℂ)*((Δ:ℂ)+4)+(ℓ:ℂ)*((ℓ:ℂ)+2))*atomic Δ ℓ x y := by
  let d:ℂ:=Δ
  have nx:=Complex.slitPlane_ne_zero X.2; have ny:=Complex.slitPlane_ne_zero Y.2
  obtain ⟨h,l⟩:=lower_params bound
  have J:=atomic_x (Δ:=d) ne X ny h l
  have K:=atomic_x (Δ:=d) ne.symm Y nx h l
  have K' : AnalyticAt ℂ (atomic d ℓ x) y := by
    convert K using 1; funext t; exact atomic_symmetric d ℓ x t
  have equation:=twisted_casimir (atomic d ℓ) ne J K'
  have gx : (fun t ↦ (t*y)^2*atomic d ℓ t y)=ᶠ[𝓝 x] (fun t ↦ dolanOsborn 0 0 (d+4) ℓ t y) :=
    (eventually_ne_nhds nx).mono (fun t ht ↦ undress d ℓ ht ny)
  have gy : (fun t ↦ (x*t)^2*atomic d ℓ x t)=ᶠ[𝓝 y] (fun t ↦ dolanOsborn 0 0 (d+4) ℓ x t) :=
    (eventually_ne_nhds ny).mono (fun t ht ↦ undress d ℓ nx ht)
  rw [casimir_germ (F:=fun z w ↦ (z*w)^2*atomic d ℓ z w) (G:=dolanOsborn 0 0 (d+4) ℓ) gx gy,
    dolan_osborn_C2 ne X Y h l,← undress d ℓ nx ny] at equation
  have ev : C2 (d+4) ℓ=d*(d+4)+(ℓ:ℂ)*((ℓ:ℂ)+2) := by unfold C2; ring
  rw [ev] at equation
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero nx ny))
  change (x*y)^2*reducedC2 (atomic d ℓ) x y=(x*y)^2*((d*(d+4)+(ℓ:ℂ)*(ℓ+2))*atomic d ℓ x y)
  linear_combination -equation

/-- Inserting any one such long wave into the checked finite-color free
reference preserves its *actual* holomorphic twist pointwise, and its
derivative vanishes on the same twist. -/
theorem protected_twist (d:ℂ) (ℓ:ℕ) (invC:ℂ) {z w:ℂ} (hz:z≠0) (hz1:z≠1) (hw:w≠1) (b:ℂ) :
    Ward2222.candidate (atomic d ℓ) invC z w z⁻¹ b=StressWick.free invC (w*b) (-(w*(1-b)/(1-w))) ∧
    HasDerivAt (fun v ↦ Ward2222.candidate (atomic d ℓ) invC v w v⁻¹ b) 0 z :=
  ⟨Ward2222.twisted_value _ _ hz hz1 hw b,Ward2222.holomorphic_ward _ _ hz hz1 hw b⟩

#print axioms atomic_C2
#print axioms protected_twist
end AdS5CFT4.SUSY.Long2222
