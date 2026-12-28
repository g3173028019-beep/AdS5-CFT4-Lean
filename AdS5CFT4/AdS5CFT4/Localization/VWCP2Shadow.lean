import AdS5CFT4.Localization.VWCP2Major
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The actual entire integer/half-integer tail sum has the original
two real derivatives, exchanged by locally uniform Gaussian
majorants, hence precisely the anti-holomorphic theta shadow.
No modular completion identity is used to infer a derivative. -/
namespace AdS5CFT4.Localization.VWCP2
open Real Complex Filter Set
open scoped Topology

noncomputable def completion (s x y:ℝ) : ℂ :=
  ∑'n:ℤ,correction ((n:ℝ)+s) x y
noncomputable def dxCompletion (s x y:ℝ) : ℂ :=
  ∑'n:ℤ,corrX ((n:ℝ)+s) x y
noncomputable def dyCompletion (s x y:ℝ) : ℂ :=
  ∑'n:ℤ,corrY ((n:ℝ)+s) x y
noncomputable def thetaShadow (s x y:ℝ) : ℂ :=
  ∑'n:ℤ,shadow ((n:ℝ)+s) x y

theorem completion_abs (s x:ℝ) {y:ℝ} (hy:0<y) :
    Summable (fun n:ℤ=>‖correction ((n:ℝ)+s) x y‖) :=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>(all_mode_bounds ((n:ℝ)+s) x hy le_rfl).1)
    (major_summable hy s)

theorem completion_x_abs (s x:ℝ) {y:ℝ} (hy:0<y) :
    Summable (fun n:ℤ=>corrX ((n:ℝ)+s) x y) :=
  Summable.of_norm_bounded (major_summable hy s)
    (fun n=>(all_mode_bounds ((n:ℝ)+s) x hy le_rfl).2.1)

theorem completion_y_abs (s x:ℝ) {y:ℝ} (hy:0<y) :
    Summable (fun n:ℤ=>corrY ((n:ℝ)+s) x y) :=
  Summable.of_norm_bounded (major_summable hy s)
    (fun n=>(all_mode_bounds ((n:ℝ)+s) x hy le_rfl).2.2)

theorem shadow_summable (s x:ℝ) {y:ℝ} (hy:0<y) :
    Summable (fun n:ℤ=>shadow ((n:ℝ)+s) x y) := by
  apply Summable.of_norm_bounded (shifted_gauss_sum (show 0<2*Real.pi*y by positivity) s)
  intro n
  unfold shadow damp
  rw [norm_mul,phase_norm,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),mul_one]
  apply le_of_eq
  congr 1
  ring

theorem actual_x_sum (s x:ℝ) {y:ℝ} (hy:0<y) :
    HasDerivAt (fun t:ℝ=>completion s t y) (dxCompletion s x y) x := by
  exact hasDerivAt_tsum
    (g:=fun (n:ℤ) (t:ℝ)=>correction ((n:ℝ)+s) t y)
    (g':=fun (n:ℤ) (t:ℝ)=>corrX ((n:ℝ)+s) t y)
    (major_summable hy s) (fun n t=>correction_x ((n:ℝ)+s) t y)
    (fun n t=>(all_mode_bounds ((n:ℝ)+s) t hy le_rfl).2.1)
    (completion_abs s 0 hy).of_norm x

theorem actual_y_sum (s x:ℝ) {y:ℝ} (hy:0<y) :
    HasDerivAt (completion s x) (dyCompletion s x y) y := by
  exact hasDerivAt_tsum_of_isPreconnected
    (g:=fun (n:ℤ) (t:ℝ)=>correction ((n:ℝ)+s) x t)
    (g':=fun (n:ℤ) (t:ℝ)=>corrY ((n:ℝ)+s) x t)
    (t:=Ioi (y/2)) (y₀:=y)
    (major_summable (by positivity : 0<y/2) s) isOpen_Ioi (convex_Ioi ..).isPreconnected
    (fun n t ht=>correction_y ((n:ℝ)+s) x (by linarith [ht.out]))
    (fun n t ht=>(all_mode_bounds ((n:ℝ)+s) x (by positivity : 0<y/2) ht.out.le).2.2)
    (show y∈Ioi (y/2) from (show y/2<y by linarith))
    (completion_abs s x hy).of_norm
    (show y∈Ioi (y/2) from (show y/2<y by linarith))

theorem mode_shadow_form (s x:ℝ) {y:ℝ} (hy:0<y) :
    (deriv (fun t:ℝ=>completion s t y) x+Complex.I*deriv (completion s x) y)/2=
      -Complex.I*((y^(-3/2:ℝ)/(16*Real.pi):ℝ):ℂ)*thetaShadow s x y := by
  rw [(actual_x_sum s x hy).deriv,(actual_y_sum s x hy).deriv]
  unfold dxCompletion dyCompletion thetaShadow
  have X:=completion_x_abs s x hy
  have Y:=completion_y_abs s x hy
  have S:=shadow_summable s x hy
  rw [←tsum_mul_left,←Summable.tsum_add X (Y.mul_left _),←tsum_div_const]
  rw [←tsum_mul_left]
  congr 1 with n
  have E:=actual_mode_shadow ((n:ℝ)+s) x hy
  rw [(correction_x ((n:ℝ)+s) x y).deriv,(correction_y ((n:ℝ)+s) x hy).deriv] at E
  exact E

theorem CP2_physical_shadow (s x:ℝ) {y:ℝ} (hy:0<y) :
    ((deriv (fun t:ℝ=>completion s t y) x+Complex.I*deriv (completion s x) y)/2)
      *((y^(3/2:ℝ):ℝ):ℂ)=thetaShadow s x y/(16*(Real.pi:ℂ)*Complex.I) := by
  rw [mode_shadow_form s x hy]
  have E:y^(-3/2:ℝ)*y^(3/2:ℝ)=1 := by rw [←Real.rpow_add hy];norm_num
  have F : ((y^(-3/2:ℝ)/(16*Real.pi):ℝ):ℂ)*((y^(3/2:ℝ):ℝ):ℂ)=
      1/(16*(Real.pi:ℂ)) := by
    rw [←Complex.ofReal_mul,div_mul_eq_mul_div,E]
    push_cast
    ring
  calc
    _ = -Complex.I*(((y^(-3/2:ℝ)/(16*Real.pi):ℝ):ℂ)*((y^(3/2:ℝ):ℝ):ℂ))*thetaShadow s x y := by ring
    _ = _ := by
      rw [F]
      simp [div_eq_mul_inv,mul_inv,Complex.inv_I]
      ring

#print axioms mode_shadow_form
#print axioms CP2_physical_shadow
end AdS5CFT4.Localization.VWCP2
