import AdS5CFT4.Perturbative.FiniteMagnonLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Recover the original infinite-string dispersion from the finite-size charges.
The two limiting integrals are evaluated independently, including the true
finite angular twist. No assumption of a fixed finite-size magnon momentum
or any quantum Lüscher correction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnon
open Real Filter Set MeasureTheory
open scoped Topology Interval
set_option linter.unusedSimpArgs false
variable {v:ℝ} (V:0<v) (W:v<1)
include V W

omit V W in
theorem half_reflect (f:ℝ→ℝ) (hf:Continuous f) (hs:∀q,f (π-q)=f q) :
    (∫ q in 0..π,f q)=2*(∫ q in 0..π/2,f q) := by
  have S:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) f π
  simp only [hs,sub_zero,show π-π/2=π/2 by ring] at S
  have A:=intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) 0 (π/2)) (hf.intervalIntegrable (μ:=volume) (π/2) π)
  linarith

omit V W in
theorem zlim_cont : Continuous (zlim v) := continuous_const.mul Real.continuous_cos.abs
theorem momlim_cont : Continuous (momlim v) :=
  (continuous_const.mul (zlim_cont (v:=v))).div
    (continuous_const.sub ((zlim_cont (v:=v)).pow 2))
    (fun q=>(limit_D_pos V W q).ne')
omit V W in
theorem zlim_reflect (q : ℝ) : zlim v (π-q)=zlim v q:=by simp [zlim,Real.cos_pi_sub]
omit V W in
theorem momlim_reflect (q : ℝ) : momlim v (π-q)=momlim v q:=by simp [momlim,zlim_reflect]
omit V W in
theorem cos_half_nonneg {q : ℝ} (h : q∈uIcc (0:ℝ) (π/2)) : 0≤cos q := by
  rw [uIcc_of_le (by positivity : (0:ℝ)≤π/2)] at h
  exact cos_nonneg_of_mem_Icc ⟨by linarith [h.1,Real.pi_pos],h.2⟩

omit V W in
theorem zlim_integral : (∫ q in 0..π,zlim v q)=2*s v := by
  rw [half_reflect _ (zlim_cont (v:=v)) (zlim_reflect (v:=v))]
  have E : (∫ q in 0..π/2,zlim v q)=∫ q in 0..π/2,s v*cos q := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [zlim,abs_of_nonneg (cos_half_nonneg hq)]
  rw [E,intervalIntegral.integral_const_mul,integral_cos,Real.sin_pi_div_two,Real.sin_zero,sub_zero,mul_one]

-- Change variable y=(s/v)sin q in the actual quarter integral; use
-- Mathlib's measured integral of (1+y²)^(-1) instead of elaborating
-- an arctangent derivative on the full parameterized charge.
theorem momlim_integral :
    (∫ q in 0..π,momlim v q)=2*Real.arctan (s v/v) := by
  rw [half_reflect _ (momlim_cont V W) (momlim_reflect (v:=v))]
  let f:ℝ→ℝ:=fun q=>s v/v*sin q
  let g:ℝ→ℝ:=fun y=>(1+y^2)⁻¹
  have H (x : ℝ) : HasDerivAt f (s v/v*cos x) x:=(Real.hasDerivAt_sin x).const_mul _
  have C:Continuous (fun x:ℝ=>s v/v*cos x):=continuous_const.mul Real.continuous_cos
  have G:Continuous g:=by
    unfold g
    exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun y=>ne_of_gt (show (0:ℝ)<1+y^2 by positivity))
  have I:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π/2) (g:=g) (fun x _=>H x) C.continuousOn G
  simp [f, g, Function.comp_def,Real.sin_pi_div_two,Real.sin_zero] at I
  have eq : (∫ q in 0..π/2,momlim v q)=∫ q in 0..π/2,(1+(s v/v*sin q)^2)⁻¹*(s v/v*cos q) := by
    apply intervalIntegral.integral_congr
    intro q hq
    have Z : 1-(1-v^2)*cos q^2=v^2+(1-v^2)*sin q^2 := by
      linear_combination -(1-v^2)*(Real.sin_sq_add_cos_sq q)
    have nz:1-(1-v^2)*cos q^2≠0:=by
      have H:=limit_D_pos V W q
      rw [zlim_square V W] at H
      exact H.ne'
    have D: 1+(s v/v*sin q)^2=(1-(1-v^2)*cos q^2)/v^2:=by
      field_simp [V.ne']
      rw [ssq V W,Z]
    dsimp
    rw [momlim,zlim_square V W,zlim,abs_of_nonneg (cos_half_nonneg hq),D]
    field_simp [nz,V.ne'] <;> ring
  rw [eq,I]

theorem sin_half_momentum : sin (Real.arctan (s v/v))=s v := by
  rw [Real.sin_arctan]
  have e:1+(s v/v)^2=(1/v)^2:=by field_simp [V.ne'];rw [ssq V W];ring
  rw [e,Real.sqrt_sq (by positivity)]
  field_simp [V.ne']

theorem actual_dispersion_limit (T : ℝ) :
    Tendsto (fun n=>(family v V W n).E T-(family v V W n).J T) atTop (𝓝 (T/π*sin (Real.arctan (s v/v)))) ∧
    Tendsto (fun n=>(family v V W n).momentum) atTop (𝓝 (2*Real.arctan (s v/v))) := by
  have H:=(integrated_excess_limit V W).const_mul (T/(2*π))
  rw [zlim_integral] at H
  have C: T/(2*π)*(2*s v)=T/π*sin (Real.arctan (s v/v)):=by
    rw [sin_half_momentum V W];ring
  rw [C] at H
  refine ⟨H.congr (fun n=>((family v V W n).actual_excess T).symm),?_⟩
  have I:=integrated_mom_limit V W
  rw [momlim_integral V W] at I
  exact I.congr (fun n=>((family v V W n).actual_momentum).symm)

end AdS5CFT4.Perturbative.FiniteMagnon
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.actual_dispersion_limit
