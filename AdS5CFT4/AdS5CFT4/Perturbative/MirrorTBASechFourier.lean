import AdS5CFT4.Perturbative.MirrorTBAUniversalInverse
import AdS5CFT4.Perturbative.XXXHalfFilledSech
import Mathlib.Analysis.Fourier.Convolution

/-! The literal real-line universal kernel s and its Fourier multiplier,
using the independently measured sech transform and its actual scaling
Jacobian; convention exp(-2π i uξ). -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorTBA
open Real Complex MeasureTheory
open scoped FourierTransform Convolution
open XXX.HalfFilled (rootDensity root_cont root_fourier)
open AdS4CFT3.MellinContactDoubleFourier (formula phase)
set_option backward.isDefEq.respectTransparency false

def sReal(G u:ℝ):ℂ:=realShift G 0 u

theorem source_scale(G u:ℝ):sReal G u=((G/2:ℝ):ℂ)*rootDensity (G/2*u):=by
  unfold sReal realShift rootDensity
  rw [Dplus_actual]
  unfold Dplus a
  simp only [Real.cos_zero,Real.sin_zero,mul_one,mul_zero,Complex.ofReal_zero,add_zero]
  rw [show π*G/2*u=π*(G/2*u) by ring]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one]
  ring

theorem sReal_L1 {G:ℝ}(H:0<G):Integrable (sReal G):=by
  have E:=shift_product_L1 H (show 0<Real.cos 0 by norm_num) (fun _=>1) measurable_const 1
    zero_le_one (fun _=>by norm_num)
  unfold sReal
  simpa only [Complex.ofReal_one,one_mul] using E

theorem sReal_cont(G:ℝ):Continuous (sReal G):=by
  rw [show sReal G=(fun u=>((G/2:ℝ):ℂ)*rootDensity (G/2*u)) from funext (source_scale G)]
  exact (root_cont.comp (by fun_prop)).const_mul _

theorem sReal_bounded {G:ℝ}(H:0<G):BddAbove (Set.range (fun x=>‖sReal G x‖)):=by
  use G/4
  rintro _ ⟨u,rfl⟩
  change ‖sReal G u‖≤G/4
  rw [source_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity:0<G/2)]
  unfold rootDensity
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have E:1≤Real.cosh (π*(G/2*u)):=Real.one_le_cosh _
  have F:1/(2*Real.cosh (π*(G/2*u)))≤1/2:=by
    apply (div_le_div_iff₀ (by positivity) (by norm_num:0<(2:ℝ))).2
    linarith
  exact (mul_le_mul_of_nonneg_left F (by positivity)).trans_eq (by ring)

theorem sReal_transform {G:ℝ}(H:0<G)(ξ:ℝ):
    𝓕 (sReal G) ξ=rootDensity (ξ/(G/2)):=by
  let r:ℝ:=G/2
  have R:0<r:=by unfold r;positivity
  rw [formula]
  let h:ℝ→ℂ:=fun t=>phase t (ξ/r)*rootDensity t
  have E:(fun u=>phase u ξ*sReal G u)=fun u=>(r:ℂ)*h (r*u):=by
    funext u
    have J:phase u ξ=phase (r*u) (ξ/r):=by
      unfold phase;congr 1;push_cast
      field_simp [Complex.ofReal_ne_zero.mpr R.ne'] <;>ring
    rw [source_scale,J]
    unfold h r
    ring
  rw [E,integral_const_mul,Measure.integral_comp_mul_left h r,
    abs_of_pos (inv_pos.mpr R),Complex.real_smul,Complex.ofReal_inv]
  have Q:(∫t:ℝ,h t)=𝓕 rootDensity (ξ/r):=by rw [formula]
  rw [Q,root_fourier,←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr R.ne'),one_mul]

def sConv(G:ℝ)(f:ℝ→ℂ):ℝ→ℂ:=sReal G ⋆[ContinuousLinearMap.mul ℂ ℂ] f

theorem sConv_L1 {G:ℝ}(H:0<G){f:ℝ→ℂ}(F:Integrable f):Integrable (sConv G f):=
  (sReal_L1 H).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) F

theorem sConv_cont {G:ℝ}(H:0<G){f:ℝ→ℂ}(F:Integrable f):Continuous (sConv G f):=
  (sReal_bounded H).continuous_convolution_left_of_integrable
    (ContinuousLinearMap.mul ℂ ℂ) (sReal_cont G) F

theorem sConv_transform {G:ℝ}(H:0<G){f:ℝ→ℂ}(F:Integrable f)(ξ:ℝ):
    𝓕 (sConv G f) ξ=rootDensity (ξ/(G/2))*𝓕 f ξ:=by
  unfold sConv
  rw [Real.fourier_mul_convolution_eq (sReal_L1 H) F,sReal_transform H]

#print axioms sReal_transform
#print axioms sConv_transform
end AdS5CFT4.Perturbative.MirrorTBA
