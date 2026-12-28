import AdS5CFT4.Gauge.StressNormalization
import AdS5CFT4.Gauge.ShearPlaneMeasure

/-! # Projecting the actual conformal CFT₄ tensor onto a transverse graviton

x₁,x₂ are integrated with Cartesian Lebesgue measure. The two surviving
boundary coordinates are t,u. This removes transverse momentum exactly:
no assumption that an arbitrary local T₁₂ point source is transverse. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearPlane
open Real MeasureTheory Set Filter TT
open scoped Topology

def position (t u : ℝ) (p : ℝ×ℝ) : Point := ![t,p.1,p.2,u]

theorem point_shear (C t u : ℝ) (p : ℝ × ℝ) (h : 0<t^2+u^2) :
    let S := t^2+u^2+(p.1^2+p.2^2)
    stressKernel C (position t u p) 1 2 1 2 =
      C/S^4*(1/2 - (p.1^2+p.2^2)/S + 4*p.1^2*p.2^2/S^2) := by
  dsimp only []
  let S := t^2+u^2+(p.1^2+p.2^2)
  have hs : 0<S := by dsimp [S]; positivity
  have m : sqr (position t u p)=S := by
    rw [sqr_sum]; simp [position,Fin.sum_univ_four,S]; ring
  have e : S^(-(4:ℝ))=(S^4)⁻¹ := by
    rw [Real.rpow_neg hs.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simp only [stressKernel,tensorTwo,m,e,shape,reflection,m]
  norm_num [δ,position]
  change _=C/S^4*(1/2-(p.1^2+p.2^2)/S+4*p.1^2*p.2^2/S^2)
  field_simp [hs.ne']; ring

private theorem fourth_mode (θ : ℝ) : (cos θ)^2*(sin θ)^2 = (1-cos (4*θ))/8 := by
  rw [show 4*θ=2*(2*θ) by ring,cos_two_mul,cos_two_mul,
    show (sin θ)^2=1-(cos θ)^2 by linarith [sin_sq_add_cos_sq θ]]; ring

private def osc (A : ℝ) (r : ℝ) := r^5/(A+r^2)^6
private theorem osc_integrable {A : ℝ} (hA : 0<A) : IntegrableOn (osc A) (Ioi 0) := by
  have eq : osc A=fun r => radial A 3 r-2*A*radial A 4 r+A^2*radial A 5 r := by
    ext r; dsimp [osc,radial]; field_simp [show A+r^2≠0 by positivity]; ring
  rw [eq]
  exact ((radial_integrable hA (n:=3) (by decide)).sub
    ((radial_integrable hA (n:=4) (by decide)).const_mul (2*A))).add
      ((radial_integrable hA (n:=5) (by decide)).const_mul (A^2))

private theorem polar_shear (C t u : ℝ) (h : 0<t^2+u^2) (p : ℝ×ℝ) :
    p.1 • stressKernel C (position t u (polarCoord.symm p)) 1 2 1 2 =
    ((C*(t^2+u^2)^2/2)*radial (t^2+u^2) 5 p.1)*(fun _ : ℝ => (1:ℝ)) p.2 -
    ((C/2)*osc (t^2+u^2) p.1)*cos (4*p.2) := by
  rw [point_shear _ _ _ _ h]
  simp only [polarCoord_symm_apply,smul_eq_mul,mul_pow]
  rw [show p.1^2*cos p.2^2 + p.1^2*sin p.2^2=p.1^2 by
    rw [←mul_add,cos_sq_add_sin_sq,mul_one]]
  have tr (a b : ℝ) : 4*(a*cos p.2^2)*(b*sin p.2^2)=4*a*b*(cos p.2^2*sin p.2^2) := by ring
  rw [tr,fourth_mode]
  dsimp only [radial,osc]; field_simp [show t^2+u^2+p.1^2 ≠ 0 by positivity]; ring

/-- Genuine transverse-plane integral of C_T I₁₂,₁₂(x)/|x|⁸. The nonconstant
angular mode cancels in the full circle; the remaining radial integral has
a factor (t²+u²)² rather than a sampled angular polarization. -/
theorem projected_CFT (C t u : ℝ) (h : 0<t^2+u^2) :
    (∫ p : ℝ×ℝ, stressKernel C (position t u p) 1 2 1 2) =
      C*π/(10*(t^2+u^2)^3) := by
  let A := t^2+u^2
  have hA : 0 < A := h
  let b : ℝ → ℝ := fun r => (C*A^2/2)*radial A 5 r
  let v : ℝ → ℝ := fun r => (C/2)*osc A r
  have bi : IntegrableOn b (Ioi 0) := (radial_integrable hA (n:=5) (by decide)).const_mul _
  have vi : IntegrableOn v (Ioi 0) := (osc_integrable hA).const_mul _
  have ci : IntegrableOn (fun θ => cos (4*θ)) (Ioo (-π) π) :=
    ((show Continuous (fun θ : ℝ => cos (4*θ)) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have c1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-π) π) := by
    exact integrableOn_const (by simp)
  rw [←integral_comp_polarCoord_symm,polarCoord_target]
  simp_rw [polar_shear C t u h]
  change ∫ p in Ioi 0 ×ˢ Ioo (-π) π, (b p.1 * (1:ℝ) - v p.1*cos (4*p.2)) ∂volume.prod volume = _
  rw [←Measure.prod_restrict,integral_sub (bi.mul_prod c1) (vi.mul_prod ci),integral_prod_mul b (fun _ => (1:ℝ)),
    integral_prod_mul v (fun θ => cos (4*θ)),angular_fourth_zero,mul_zero,sub_zero]
  simp only [b,integral_const_mul,radial_mass hA (n:=5) (by decide),Nat.cast_ofNat,integral_const,
    MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one]
  rw [volume_real_Ioo_of_le (by linarith [pi_pos])]
  change _=C*π/(10*A^3); field_simp [hA.ne']; ring

#print axioms projected_CFT
end AdS5CFT4.Gauge.ShearPlane
