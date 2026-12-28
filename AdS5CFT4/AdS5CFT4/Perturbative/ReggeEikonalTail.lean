import AdS5CFT4.Perturbative.ReggeEikonalCore

/-! From actual Fourier heat kernel evaluate both endpoints in D=10.
With fixed positive a, the core at b=0 is finite; at large impact
|b| the Green coefficient tends to 1/(2π⁴|b|⁶). In the physical
chosen eikonal convention χ=(1/2S) Fourier A_tree and leading Born
8πG₁₀S² kernel, the gravity tail is 2G₁₀S/(π³|b|⁶).
This is the approximate Gaussian-smeared Born kernel only. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ReggeEikonal
open Real Complex Filter Set MeasureTheory
open scoped Topology

def cutoffTail (y:ℝ):ℝ:=Real.exp (-y)*(y^2+2*y+2)

theorem cutoffTail_zero:Tendsto cutoffTail atTop (𝓝 0):=by
  have A:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have B:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have C:=Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have T: Tendsto (fun y:ℝ=>y^2*Real.exp (-y)+2*(y^1*Real.exp (-y))+2*(y^0*Real.exp (-y))) atTop (𝓝 0):=by
    simpa using (A.add (B.const_mul 2)).add (C.const_mul 2)
  apply T.congr
  intro y
  unfold cutoffTail
  ring

theorem normed_ray_profile {a r:ℝ}(ha:0<a)(hr:0<r){u:Q8}(hu:‖u‖=1):
    r^6*(green a (r•u)).re=(2-cutoffTail (r^2/(4*a)))/(4*Real.pi^4):=by
  have N:‖r•u‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
  have h:r•u≠0:=norm_pos_iff.mp (by rwa [N])
  rw [green_exact ha h,Complex.ofReal_re,N]
  unfold cutoffTail
  rw [show r^2/4/a=r^2/(4*a) by ring]
  field_simp [hr.ne',Real.pi_ne_zero]
  ring

theorem gravity_tail {a:ℝ}(ha:0<a){u:Q8}(hu:‖u‖=1):
    Tendsto (fun r:ℝ=>r^6*(green a (r•u)).re) atTop (𝓝 (1/(2*Real.pi^4))):=by
  have L:Tendsto (fun r:ℝ=>r^2/(4*a)) atTop atTop:=
    (tendsto_pow_atTop (n:=2) (by decide)).atTop_div_const (by positivity)
  have T: Tendsto (fun r:ℝ=>(2-cutoffTail (r^2/(4*a)))/(4*Real.pi^4)) atTop (𝓝 (1/(2*Real.pi^4))):=by
    have K:=((cutoffTail_zero.comp L).const_sub 2).div_const (4*Real.pi^4)
    convert K using 1 <;>simp [Function.comp_def] <;>ring
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (normed_ray_profile ha hr hu).symm

def eikonalPhase (G S a:ℝ)(x:Q8):ℂ:=(4*(Real.pi:ℂ)*G*S)*green a x

theorem eikonal_core (G S:ℝ){a:ℝ}(ha:0<a):
    eikonalPhase G S a 0=(G*S/(192*Real.pi^3*a^3):ℝ):=by
  rw [eikonalPhase,green_core ha]
  push_cast
  field_simp [Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr ha.ne',
    show (Real.pi:ℂ)≠0 from Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem eikonal_tail (G S:ℝ){a:ℝ}(ha:0<a){u:Q8}(hu:‖u‖=1):
    Tendsto (fun r:ℝ=>r^6*(eikonalPhase G S a (r•u)).re) atTop (𝓝 (2*G*S/Real.pi^3)):=by
  have E:(fun r:ℝ=>r^6*(eikonalPhase G S a (r•u)).re)=
      fun r=>4*Real.pi*G*S*(r^6*(green a (r•u)).re):=by
    funext r
    unfold eikonalPhase
    have K:(4*(Real.pi:ℂ)*G*S)=((4*Real.pi*G*S:ℝ):ℂ):=by push_cast;rfl
    rw [K,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [E]
  convert (gravity_tail ha hu).const_mul (4*Real.pi*G*S) using 1
  field_simp [Real.pi_ne_zero]
  ring

#print axioms gravity_tail
#print axioms eikonal_core
#print axioms eikonal_tail
end AdS5CFT4.Perturbative.ReggeEikonal
