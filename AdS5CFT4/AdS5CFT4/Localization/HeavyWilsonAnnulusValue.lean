import AdS5CFT4.Localization.HeavyWilsonAnnulusProjection
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.HeavyWilsonRectangle
/-- Scaled semicircle integral with the exact actual change of variable. -/
theorem scaled_projection{c:ℝ}(C:0<c)(s:ℝ):
    (∫x:ℝ,2*sqrt (4*c-x^2)*exp (s*x))/(4*π)=c*besselRatio (s^2*c):=by
  have S:0<sqrt c:=sqrt_pos.mpr C
  let f:ℝ→ℝ:=fun y↦2*sqrt (4*c-y^2)*exp (s*y)
  have E(y:ℝ):f (sqrt c*y)=2*sqrt c*sqrt (4-y^2)*exp (s*sqrt c*y):=by
    unfold f
    rw [mul_pow,sq_sqrt C.le,show 4*c-c*y^2=c*(4-y^2) by ring,sqrt_mul C.le]
    ring_nf
  have F: (∫y:ℝ,f (sqrt c*y))=(sqrt c)⁻¹*(∫y:ℝ,f y):=by
    rw [Measure.integral_comp_mul_left];simp [abs_of_pos S,smul_eq_mul]
  simp_rw [E] at F
  have K:∀y:ℝ,2*sqrt c*sqrt (4-y^2)*exp (s*sqrt c*y)=
      2*sqrt c*((Icc (-2:ℝ) 2).indicator (fun y↦sqrt (4-y^2)*exp (s*sqrt c*y)) y):=by
    intro y
    by_cases T:y∈Icc (-2:ℝ) 2
    · simp [T];ring
    · have M:4-y^2≤0:=by
        rw [mem_Icc,←abs_le] at T
        have Q:2≤|y|:=le_of_lt (lt_of_not_ge T)
        have B:= (sq_le_sq₀ (by norm_num : (0:ℝ)≤2) (abs_nonneg y)).mpr Q
        rw [sq_abs] at B
        linarith
      simp [T,sqrt_eq_zero_of_nonpos M]
  simp_rw [K] at F
  rw [integral_const_mul,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num:(-2:ℝ)≤2)] at F
  have J:=semicircle_laplace (s*sqrt c)
  unfold semicircle at J
  rw [mul_pow,sq_sqrt C.le] at J
  change (∫y:ℝ,f y)/(4*π)=_
  let I:ℝ:=∫y in (-2:ℝ)..2,sqrt (4-y^2)*exp (s*sqrt c*y)
  change 1/(2*π)*I=besselRatio (s^2*c) at J
  change 2*sqrt c*I=(sqrt c)⁻¹*(∫y:ℝ,f y) at F
  have JJ:I=(2*π)*besselRatio (s^2*c):=by
    rw [←J];field_simp [pi_ne_zero]
  have G:(∫y:ℝ,f y)=2*c*I:=by
    have T:=congrArg (fun x:ℝ↦sqrt c*x) F
    change sqrt c*(2*sqrt c*I)=sqrt c*((sqrt c)⁻¹*(∫y:ℝ,f y)) at T
    rw [←mul_assoc,←mul_assoc,show sqrt c*2*sqrt c=2*c by nlinarith [sq_sqrt C.le]] at T
    rw [←mul_assoc,mul_inv_cancel₀ S.ne',one_mul] at T
    exact T.symm
  rw [G,JJ]
  field_simp [pi_ne_zero];ring

def annulus(μ:ℝ):Set (ℝ×ℝ):=disc (μ+1)\disc μ
theorem annulus_measure{μ:ℝ}(M:0<μ)(s:ℝ):
    (∫p, (annulus μ).indicator (fun p:ℝ×ℝ↦exp (s*p.1)) p ∂plane)/(4*π)=limit μ (s^2):=by
  have P:0<μ+1:=by positivity
  have E(p:ℝ×ℝ):(annulus μ).indicator (fun p:ℝ×ℝ↦exp (s*p.1)) p=planeWeight (μ+1) s p-planeWeight μ s p:=by
    unfold annulus planeWeight
    by_cases H:p∈disc μ
    · have J:p∈disc (μ+1):=by change p.1^2+p.2^2≤4*(μ+1);change p.1^2+p.2^2≤4*μ at H;linarith
      simp [H,J]
    · by_cases J:p∈disc (μ+1)<;>simp [H,J]
  simp_rw [E];rw [integral_sub (plane_i P s) (plane_i M s),sub_div,disc_projection P,disc_projection M,scaled_projection P s,scaled_projection M s]
  rfl
#print axioms disc_projection
#print axioms annulus_measure
end AdS5CFT4.Localization.HeavyWilsonRectangle
