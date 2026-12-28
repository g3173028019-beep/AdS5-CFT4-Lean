import AdS5CFT4.Perturbative.QSCGammaPrimeKernel
import AdS5CFT4.Perturbative.QSCShortCutSourceInverse

/-! Actual Γ′ convolution, using the inverse-Zhukovsky unit circle
to parametrize the two banks of the physical short cut. This is
the oriented contour convention of Eq.(4.10): negative Laurent
sources are positive powers on the inverse-coordinate circle. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.GammaPrime
open Complex Set Metric
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def rapidJac(g:ℝ)(w:ℂ):ℂ:=(g:ℂ)*(1-(w⁻¹)^2)
def gammaDensity(g:ℝ)(u:ℂ)(c:ℕ→ℂ)(w:ℂ):ℂ:=
  kernel (u-rapidity g w)*(w*sourceSeries c w)*rapidJac g w

def gammaPrime(g:ℝ)(u:ℂ)(c:ℕ→ℂ):ℂ:=(∮ w in C(0,1),gammaDensity g u c w)

theorem circle_rapidity_real(g:ℝ){w:ℂ}(W:w∈sphere (0:ℂ) 1):
    (rapidity g w).im=0:=by
  have A:‖w‖=1:=by simpa [mem_sphere,dist_zero_right] using W
  unfold rapidity
  rw [Complex.inv_eq_conj A]
  simp [Complex.mul_im,Complex.add_im,Complex.conj_im]

theorem density_arg_strip(g:ℝ){u w:ℂ}{k:ℤ}(U:u∈imStrip k)(W:w∈sphere (0:ℂ) 1):
    u-rapidity g w∈imStrip k:=by
  obtain ⟨A,B⟩:=U
  change (k:ℝ)<(u-rapidity g w).im ∧ (u-rapidity g w).im<(k:ℝ)+1
  rw [Complex.sub_im,circle_rapidity_real g W,sub_zero]
  exact ⟨A,B⟩

theorem imStrip_shift{k:ℤ}{u:ℂ}(U:u∈imStrip k):u+I∈imStrip (k+1):=by
  obtain ⟨A,B⟩:=U
  constructor <;> simp [Complex.add_im] <;> linarith

theorem imStrip_slit(g:ℝ){u:ℂ}{k:ℤ}(U:u∈imStrip k):u∈slit g:=by
  intro H
  -- It is simpler to use the noninteger imaginary component directly.
  obtain ⟨L,R⟩:=U
  rw [H.1] at L R
  have A:k<0:=by exact_mod_cast L
  have B:(0:ℤ)<k+1:=by exact_mod_cast R
  omega

theorem gamma_density_continuous(g:ℝ){u:ℂ}{k:ℤ}(U:u∈imStrip k)(c:ℕ→ℂ)
    (C:Summable (fun i=>‖c i‖)):ContinuousOn (gammaDensity g u c) (sphere 0 1):=by
  intro w W
  have Wn:‖w‖=1:=by simpa [mem_sphere,dist_zero_right] using W
  have W0:w≠0:=norm_pos_iff.mp (by rw [Wn];norm_num)
  have R:ContinuousAt (rapidity g) w:=by
    unfold rapidity
    exact continuousAt_const.mul (continuousAt_id.add (continuousAt_id.inv₀ W0))
  have J:ContinuousAt (rapidJac g) w:=by
    unfold rapidJac
    exact continuousAt_const.mul (continuousAt_const.sub ((continuousAt_id.inv₀ W0).pow 2))
  have Q:ContinuousAt (fun v=>u-rapidity g v) w:=continuousAt_const.sub R
  have K:ContinuousAt (fun v=>kernel (u-rapidity g v)) w:=
    ContinuousAt.comp (f:=fun v=>u-rapidity g v) (g:=kernel)
      (kernel_continuousAt (density_arg_strip g U W)) Q
  have S:=source_series_continuous c C w (show w∈closedBall 0 1 by
    simpa [mem_closedBall,dist_zero_right,Wn])
  unfold gammaDensity
  exact (K.continuousWithinAt.mul (continuousAt_id.continuousWithinAt.mul
    (S.mono sphere_subset_closedBall))).mul J.continuousWithinAt

theorem gamma_density_shift(g:ℝ){u w:ℂ}{k:ℤ}(U:u∈imStrip k)(W:w∈sphere (0:ℂ) 1)
    (c:ℕ→ℂ):
    gammaDensity g (u+I) c w-gammaDensity g u c w=
      -(g:ℂ)/(2*Real.pi*I)*(sourceSeries c w*(w^2-1)/(w*(u-rapidity g w))):=by
  have Wn:‖w‖=1:=by simpa [mem_sphere,dist_zero_right] using W
  have W0:w≠0:=norm_pos_iff.mp (by rw [Wn];norm_num)
  have R:=density_arg_strip g U W
  have N:u-rapidity g w≠0:=imStrip_nonzero R
  unfold gammaDensity rapidJac
  rw [show u+I-rapidity g w=(u-rapidity g w)+I by ring,
    show kernel ((u-rapidity g w)+I)*(w*sourceSeries c w)*((g:ℂ)*(1-(w⁻¹)^2))-
         kernel (u-rapidity g w)*(w*sourceSeries c w)*((g:ℂ)*(1-(w⁻¹)^2))=
         (kernel ((u-rapidity g w)+I)-kernel (u-rapidity g w))*(w*sourceSeries c w)*((g:ℂ)*(1-(w⁻¹)^2)) by ring,
    kernel_shift R]
  field_simp [W0,N,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,I_ne_zero] <;> ring

theorem actual_gammaPrime_shift(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k)(c:ℕ→ℂ)
    (C:Summable (fun i=>‖c i‖)):
    gammaPrime g (u+I) c-gammaPrime g u c=
      (exterior g u)⁻¹*sourceSeries c (exterior g u)⁻¹:=by
  have A:CircleIntegrable (gammaDensity g (u+I) c) 0 1:=
    (gamma_density_continuous g (imStrip_shift U) c C).circleIntegrable (by norm_num)
  have B:CircleIntegrable (gammaDensity g u c) 0 1:=
    (gamma_density_continuous g U c C).circleIntegrable (by norm_num)
  have E:(∮ w in C(0,1),gammaDensity g (u+I) c w-gammaDensity g u c w)=sourceContour g u c:=by
    unfold sourceContour
    rw [←circleIntegral.integral_const_mul]
    apply circleIntegral.integral_congr zero_le_one
    intro w W
    exact gamma_density_shift g U W c
  unfold gammaPrime
  rw [←circleIntegral.integral_sub A B,E]
  exact actual_source_inverse g G (imStrip_slit g U) c C

#print axioms actual_gammaPrime_shift
end AdS5CFT4.Perturbative.QSC.GammaPrime
