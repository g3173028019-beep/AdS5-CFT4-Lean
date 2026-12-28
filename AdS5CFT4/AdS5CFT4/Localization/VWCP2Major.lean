import AdS5CFT4.Localization.VWCP2Mode
import AdS5CFT4.Localization.SphereU1HeatSpectrum

/-! Absolute Gaussian majorants for the actual nonholomorphic modes
and both real derivatives, uniform for y≥positive lower bound.
True shifted Z lattice, so both CP² flux sectors are included. -/
namespace AdS5CFT4.Localization.VWCP2
open Real Complex

theorem shifted_gauss_sum {c:ℝ} (hc:0<c) (s:ℝ) :
    Summable (fun n:ℤ=>Real.exp (-c*((n:ℝ)+s)^2)) := by
  have S := (SphereU1HeatSpectrum.gauss_sum (show 0<c/2 by positivity)).mul_left (Real.exp (c*s^2))
  apply S.of_nonneg_of_le (fun _=>Real.exp_nonneg _)
  intro n
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have H : (n:ℝ)^2/2-s^2≤((n:ℝ)+s)^2 := by nlinarith only [sq_nonneg ((n:ℝ)+2*s)]
  have P:=mul_le_mul_of_nonneg_left H hc.le
  linarith

theorem poly_gauss_sum {c:ℝ} (hc:0<c) (s:ℝ) :
    Summable (fun n:ℤ=>(1+((n:ℝ)+s)^2)*Real.exp (-c*((n:ℝ)+s)^2)) := by
  apply ((shifted_gauss_sum (show 0<c/2 by positivity) s).mul_left (1+2/c)).of_nonneg_of_le
    (fun _=>by positivity)
  intro n
  let v:=((n:ℝ)+s)^2
  have hv:0≤v:=sq_nonneg _
  have H : 1+v≤(1+2/c)*Real.exp (c*v/2) := calc
    _≤(1+2/c)*(1+c*v/2):=by
      have E : (1+2/c)*(1+c*v/2)-(1+v)=2/c+c*v/2 := by field_simp [hc.ne'];ring
      have F : 0≤2/c+c*v/2 := by positivity
      linarith only [E,F]
    _≤_:=mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (c*v/2)) (by positivity)
  change (1+v)*Real.exp (-c*v)≤(1+2/c)*Real.exp (-(c/2)*v)
  calc
    _ ≤ ((1+2/c)*Real.exp (c*v/2))*Real.exp (-c*v) :=
      mul_le_mul_of_nonneg_right H (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc,←Real.exp_add];congr 1;congr 1;ring

noncomputable def C0 (z:ℝ) := z^(-1/2:ℝ)/(4*Real.pi)
noncomputable def C1 (z:ℝ) := z^(-3/2:ℝ)/(8*Real.pi)
noncomputable def modeMajor (z k:ℝ) :=
  (C0 z+2*Real.pi*C0 z+C1 z)*(1+k^2)*damp k z

theorem major_summable {z:ℝ} (hz:0<z) (s:ℝ) :
    Summable (fun n:ℤ=>modeMajor z ((n:ℝ)+s)) := by
  unfold modeMajor damp
  convert (poly_gauss_sum (show 0<2*Real.pi*z by positivity) s).mul_left (C0 z+2*Real.pi*C0 z+C1 z)
    using 1
  funext n
  rw [mul_assoc]
  congr 1
  congr 1
  ring

theorem amp_local_bound (k:ℝ) {z y:ℝ} (hz:0<z) (hzY:z≤y) :
    amp k y≤C0 z*damp k z := by
  have Y:=hz.trans_le hzY
  have P : y^(-1/2:ℝ)≤z^(-1/2:ℝ) := Real.rpow_le_rpow_of_nonpos hz hzY (by norm_num)
  have D : damp k y≤damp k z := by
    unfold damp
    apply Real.exp_le_exp.mpr
    have H:=mul_le_mul_of_nonneg_left hzY (show 0≤2*Real.pi*k^2 by positivity)
    linarith
  exact (amp_bound k Y).trans (mul_le_mul (div_le_div_of_nonneg_right P (by positivity)) D (Real.exp_nonneg _) (by unfold C0;positivity))

theorem shadow_local_bound (k:ℝ) {z y:ℝ} (hz:0<z) (hzY:z≤y) :
    y^(-3/2:ℝ)/(8*Real.pi)*damp k y≤C1 z*damp k z := by
  have Y:=hz.trans_le hzY
  have P : y^(-3/2:ℝ)≤z^(-3/2:ℝ) := Real.rpow_le_rpow_of_nonpos hz hzY (by norm_num)
  have D : damp k y≤damp k z := by
    unfold damp
    apply Real.exp_le_exp.mpr
    have H:=mul_le_mul_of_nonneg_left hzY (show 0≤2*Real.pi*k^2 by positivity)
    linarith
  exact mul_le_mul (div_le_div_of_nonneg_right P (by positivity)) D (Real.exp_nonneg _) (by unfold C1;positivity)

theorem correction_norm (k x:ℝ) {y:ℝ} (hy:0<y) :
    ‖correction k x y‖=amp k y := by
  unfold correction
  rw [norm_mul,phase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (amp_nonneg k hy),mul_one]

theorem correction_x_norm (k x:ℝ) {y:ℝ} (hy:0<y) :
    ‖corrX k x y‖=2*Real.pi*k^2*amp k y := by
  unfold corrX
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_neg,abs_of_nonneg (show 0≤2*Real.pi*k^2 by positivity),correction_norm k x hy]

theorem correction_y_norm (k x:ℝ) {y:ℝ} (hy:0<y) :
    ‖corrY k x y‖≤2*Real.pi*k^2*amp k y+y^(-3/2:ℝ)/(8*Real.pi)*damp k y := by
  unfold corrY ampD
  rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have HA:=amp_nonneg k hy
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by unfold damp;positivity)])

theorem all_mode_bounds (k x:ℝ) {z y:ℝ} (hz:0<z) (hzY:z≤y) :
    ‖correction k x y‖≤modeMajor z k ∧
    ‖corrX k x y‖≤modeMajor z k ∧
    ‖corrY k x y‖≤modeMajor z k := by
  have Y:=hz.trans_le hzY
  have A:=amp_local_bound k hz hzY
  have B:=shadow_local_bound k hz hzY
  have C:=mul_le_mul_of_nonneg_left A (show 0≤2*Real.pi*k^2 by positivity)
  have C0p : 0≤C0 z := by unfold C0;positivity
  have C1p : 0≤C1 z := by unfold C1;positivity
  have D : 0≤damp k z := by unfold damp;positivity
  have H : C0 z*damp k z+2*Real.pi*k^2*(C0 z*damp k z)+C1 z*damp k z≤modeMajor z k := by
    unfold modeMajor
    have p1 : 0≤2*Real.pi*C0 z*damp k z := by positivity
    have p2 : 0≤C0 z*k^2*damp k z := by positivity
    have p3 : 0≤C1 z*k^2*damp k z := by positivity
    nlinarith only [p1,p2,p3]
  have hA:0≤C0 z*damp k z:=by positivity
  have hB:0≤2*Real.pi*k^2*(C0 z*damp k z):=by positivity
  have hC:0≤C1 z*damp k z:=by positivity
  refine ⟨?_,?_,?_⟩
  · rw [correction_norm k x Y]
    exact A.trans (by linarith)
  · rw [correction_x_norm k x Y]
    exact C.trans (by linarith)
  · exact (correction_y_norm k x Y).trans ((add_le_add C B).trans (by linarith))

#print axioms major_summable
#print axioms all_mode_bounds
end AdS5CFT4.Localization.VWCP2
