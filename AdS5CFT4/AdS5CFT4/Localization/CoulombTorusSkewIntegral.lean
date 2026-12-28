import AdS5CFT4.Localization.CoulombTorusPlaneIntegral
import AdS5CFT4.Localization.CoulombTorusLattice
/-! Integrate the actual oblique torus lift, not a rectangular
replacement. The shear is removed by the genuine inner-line
translation and each stretch by the actual Lebesgue scaling.
The full two-dimensional density is integrable first; its
measured Jacobian factor is 1/(k₁k₂). -/
noncomputable section
open Real Complex UpperHalfPlane MeasureTheory
namespace AdS5CFT4.Localization.CoulombTorus
open CircleImageKernel

def skewKernel(a k1 k2 θ:ℝ)(q:ℝ×ℝ):ℝ:=
  planeKernel a (k2*q.1,k1*(q.2+θ*q.1))

theorem skew_slice_I{a k1:ℝ}(A:0 < a)(K:0 < k1)(k2 θ y:ℝ):
    Integrable (fun x:ℝ=>skewKernel a k1 k2 θ (y,x)):=by
  have H:Integrable (fun x:ℝ=>planeKernel a (k2*y,x)):=by
    rw [plane_slice A (k2*y)]
    exact kernel_integrable (by norm_num) (by positivity)
  exact ((H.comp_mul_left' K.ne').comp_add_right (θ*y))

theorem skew_slice{a k1:ℝ}(K:0 < k1)(k2 θ y:ℝ):
    (∫x:ℝ,skewKernel a k1 k2 θ (y,x))=
      k1⁻¹*(∫x:ℝ,planeKernel a (k2*y,x)):=by
  unfold skewKernel
  have H:=MeasureTheory.integral_add_right_eq_self (μ:=volume)
    (fun x:ℝ=>planeKernel a (k2*y,k1*x)) (θ*y)
  have E:=Measure.integral_comp_mul_left (fun x:ℝ=>planeKernel a (k2*y,x)) k1
  rw [H,E]
  simp [abs_of_pos (inv_pos.mpr K),smul_eq_mul]

theorem skew_I{a k1 k2:ℝ}(A:0 < a)(K:0 < k1)(L:0 < k2)(θ:ℝ):
    Integrable (skewKernel a k1 k2 θ):=by
  have M:Continuous (skewKernel a k1 k2 θ):=
    (plane_cont A).comp (by fun_prop : Continuous (fun q:ℝ×ℝ=>(k2*q.1,k1*(q.2+θ*q.1))))
  rw [Measure.volume_eq_prod]
  apply (integrable_prod_iff M.aestronglyMeasurable).2
  constructor
  · exact Filter.Eventually.of_forall (skew_slice_I A K k2 θ)
  · have H:Integrable (fun y:ℝ=> (231*π/1024)*kernel (13/2) (Real.sqrt a) (k2*y)):=
      ((kernel_integrable (by norm_num) (sqrt_pos.mpr A)).comp_mul_left' L.ne').const_mul _
    refine (H.const_mul k1⁻¹).congr (Filter.Eventually.of_forall (fun y=>?_))
    have E:(∫x:ℝ,‖skewKernel a k1 k2 θ (y,x)‖)=∫x:ℝ,skewKernel a k1 k2 θ (y,x):=by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change ‖skewKernel a k1 k2 θ (y,x)‖=skewKernel a k1 k2 θ (y,x)
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold skewKernel planeKernel;positivity)]
    change k1⁻¹*((231*π/1024)*kernel (13/2) (Real.sqrt a) (k2*y))=
      ∫x:ℝ,‖skewKernel a k1 k2 θ (y,x)‖
    rw [E,skew_slice K,plane_slice_integral A]

theorem actual_skew{a k1 k2:ℝ}(A:0 < a)(K:0 < k1)(L:0 < k2)(θ:ℝ):
    (∫q:ℝ×ℝ,skewKernel a k1 k2 θ q)=π/(6*a^6*k1*k2):=by
  have H:=skew_I A K L θ
  rw [Measure.volume_eq_prod] at H ⊢
  rw [integral_prod _ H]
  simp_rw [skew_slice K]
  rw [integral_const_mul]
  have E:=Measure.integral_comp_mul_left (fun y:ℝ=>∫x:ℝ,planeKernel a (y,x)) k2
  change k1⁻¹*(∫y:ℝ,(fun y:ℝ=>∫x:ℝ,planeKernel a (y,x)) (k2*y))=_
  rw [E]
  simp only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr L),smul_eq_mul]
  have J:=plane_integrable A
  rw [Measure.volume_eq_prod] at J
  rw [←integral_prod _ J,←Measure.volume_eq_prod,actual_plane A]
  ring

def physicalCellKernel(τ:ℍ)(a b:ℝ)(q:ℝ×ℝ):ℝ:=
  1/(a+b*‖(q.1:ℂ)*(τ:ℂ)+q.2‖^2/τ.im)^7

theorem physicalCell_eq(τ:ℍ){b:ℝ}(B:0 < b)(a:ℝ):
    physicalCellKernel τ a b=skewKernel a (Real.sqrt (b/τ.im)) (Real.sqrt (b*τ.im)) τ.re:=by
  ext q
  unfold physicalCellKernel skewKernel planeKernel
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,add_zero,sub_zero]
  have Y:=τ.im_pos
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity :0≤b*τ.im),Real.sq_sqrt (by positivity :0≤b/τ.im)]
  congr 2
  rw [show (τ:ℂ).re=τ.re from rfl,show (τ:ℂ).im=τ.im from rfl]
  field_simp [Y.ne']
  ring

theorem physical_cell_I(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b):Integrable (physicalCellKernel τ a b):=by
  rw [physicalCell_eq τ B]
  have :=τ.im_pos
  exact skew_I A (by positivity) (by positivity) _
theorem physical_cell_integral(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b):
    (∫q:ℝ×ℝ,physicalCellKernel τ a b q)=π/(6*b*a^6):=by
  rw [physicalCell_eq τ B]
  have Y:=τ.im_pos
  rw [actual_skew A (by positivity :0 < Real.sqrt (b/τ.im)) (by positivity :0 < Real.sqrt (b*τ.im))]
  have H:Real.sqrt (b/τ.im)*Real.sqrt (b*τ.im)=b:=by
    rw [←Real.sqrt_mul (by positivity :0≤b/τ.im)]
    have E:b/τ.im*(b*τ.im)=b^2:=by field_simp [Y.ne']
    rw [E,Real.sqrt_sq B.le]
  rw [mul_assoc (6*a^6),H]
  ring

#print axioms skew_I
#print axioms actual_skew
#print axioms physical_cell_integral
end AdS5CFT4.Localization.CoulombTorus
