import AdS5CFT4.SUSY.ModularSpectralHessian

/-! At the order-three elliptic point the physical tangent is
a genuine 120-degree rotation. The invariant quadratic part
of every regular isolated nonprotected dimension is isotropic;
unlike order two, there is a scalar curvature coefficient.
Neither its sign nor the numerical value of the dimension is
fixed by S-duality. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Filter
open scoped Topology

def axis (x y:ℝ):ℂ:=x • (1:ℂ)+y • Complex.I
def bθ:ℝ:=Real.sqrt 3/2
lemma bθ_sq:bθ^2=3/4:=by unfold bθ; nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ))]

lemma axis_eta (z:ℂ):axis z.re z.im=z:=by
  apply Complex.ext <;>simp [axis,Complex.real_smul] <;> norm_num

lemma R_one:tangent (-1) rho 1=axis (-1/2) bθ:=by
  rw [tangent_apply,STinv_slope,mul_one]
  apply Complex.ext <;>simp [axis,bθ,rho_re,rho_im,Complex.real_smul] <;> norm_num

lemma R_I:tangent (-1) rho Complex.I=axis (-bθ) (-1/2):=by
  rw [tangent_apply,STinv_slope]
  apply Complex.ext <;>simp [axis,bθ,rho_re,rho_im,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> norm_num

lemma bilinear_axes (B:Hess)(x y u v:ℝ):
    B (axis x y) (axis u v)=
      x*u*B 1 1+x*v*B 1 Complex.I+
      y*u*B Complex.I 1+y*v*B Complex.I Complex.I:=by
  unfold axis
  rw [map_add B,map_smul B,map_smul B]
  change x*B 1 (u • (1:ℂ)+v • Complex.I)+y*B Complex.I (u • (1:ℂ)+v • Complex.I)=_
  rw [map_add (B 1),map_add (B Complex.I),map_smul,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

/-- The symmetric part of the actual bilinear second jet is
isotropic, even without importing the Schwarz symmetry theorem.
If B is symmetric, the individual mixed partials vanish. -/
theorem invariant_form (B:Hess)
    (H:∀v w:ℂ,B (tangent (-1) rho v) (tangent (-1) rho w)=B v w):
    B 1 1=B Complex.I Complex.I ∧ B 1 Complex.I+B Complex.I 1=0:=by
  have A:=H 1 1
  rw [R_one,bilinear_axes] at A
  have J:=H 1 Complex.I
  rw [R_one,R_I,bilinear_axes] at J
  have K:=H Complex.I 1
  rw [R_I,R_one,bilinear_axes] at K
  let x:=B 1 1-B Complex.I Complex.I
  let y:=B 1 Complex.I+B Complex.I 1
  have E1:3*x+2*bθ*y=0:=by
    dsimp [x,y]
    linear_combination -4*A+4*B Complex.I Complex.I*bθ_sq
  have E2:3*y-2*bθ*x=0:=by
    dsimp [x,y]
    linear_combination -2*J-2*K-2*(B 1 Complex.I+B Complex.I 1)*bθ_sq
  have Z:12*x=0:=by linear_combination 3*E1-2*bθ*E2-4*x*bθ_sq
  have X:x=0:=by linarith
  rw [X,mul_zero,sub_zero] at E2
  have Y:y=0:=by linarith
  exact ⟨sub_eq_zero.mp X,Y⟩

theorem invariant_quadratic (B:Hess)
    (H:∀v w:ℂ,B (tangent (-1) rho v) (tangent (-1) rho w)=B v w)(v:ℂ):
    B v v=B 1 1*Complex.normSq v:=by
  obtain ⟨A,S⟩:=invariant_form B H
  conv_lhs=>rw [←axis_eta v,bilinear_axes]
  rw [Complex.normSq_apply,←A]
  linear_combination (v.re*v.im)*S


theorem actual_isotropic_hessian (F:ℂ→ℝ)(B:Hess)(D:DifferentiableAt ℝ F rho)
    (Dnear:∀ᶠ z in 𝓝 rho,DifferentiableAt ℝ F z)
    (D2:HasFDerivAt (fderiv ℝ F) B rho)
    (W:F∘mob (-1) =ᶠ[𝓝 rho] F)(v:ℂ):
    B v v=B 1 1*Complex.normSq v:=by
  apply invariant_quadratic
  apply actual_hessian_covariance (denominator_ne rho_upper) STinv_fixed _ F B D Dnear D2 W
  rw [STinv_slope]
  intro H
  have Z:=congrArg Complex.re H
  simp [rho_re] at Z <;>norm_num at Z

#print axioms invariant_form
#print axioms actual_isotropic_hessian
end AdS5CFT4.SUSY.ModularSpectrum
