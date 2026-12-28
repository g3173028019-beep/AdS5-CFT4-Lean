import AdS5CFT4.Gauge.STUCriticalAbsorption
import AdS5CFT4.Gauge.STUCriticalSusceptibility
/-! Actual incoherent long-wavelength fixed-energy susceptibility
and diffusion of the single-charge thermal state. This uses the
dissipative coefficient calculated by the original coupled Maxwell/
Einstein horizon flux. The hydrodynamic Landau law J=−σ_Q T∇(μ/T)
is the constitutive physical input; no claim of an all-frequency
or finite-k bulk QNM branch is made. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter Set
open scoped Topology
def fixedE_h(H0 x:ℝ):ℝ:=H0/sqrt (root x)
def fixedE_rho(G H0 x:ℝ):ℝ:=rho G (fixedE_h H0 x) x
def fixedE_susc(G H0 x:ℝ):ℝ:=deriv beta x/deriv (fixedE_rho G H0) x
def diffusion(G H0 x:ℝ):ℝ:=sigmaQ G (fixedE_h H0 x) x*temp (fixedE_h H0 x) x*fixedE_susc G H0 x
theorem actual_root_jet(x:ℝ):HasDerivAt root (x/root x) x:=by
  unfold root
  convert ((hasDerivAt_pow 2 x).const_add 1).sqrt (by positivity) using 1
  norm_num
  ring
theorem fixedE_h_pos {H0:ℝ}(hp:0<H0)(x:ℝ):0<fixedE_h H0 x:=by unfold fixedE_h;positivity [root_pos x]
theorem actual_fixed_energy {H0 G:ℝ}(hp:0<H0)(gp:0<G)(x:ℝ):
    energy G (fixedE_h H0 x) x=3*H0^4/(16*π*G):=by
  have R:0<root x:=root_pos x
  have SQ:0<sqrt (root x):=sqrt_pos.mpr R
  unfold energy fixedE_h
  field_simp [gp.ne',pi_ne_zero,SQ.ne']
  rw [show sqrt (root x)^4=(sqrt (root x)^2)^2 by ring,sq_sqrt R.le,show root x^2=1+x^2 from sq_sqrt (by positivity)]
  <;>ring
theorem actual_fixedE_h_jet(H0 x:ℝ):
    HasDerivAt (fixedE_h H0) (-fixedE_h H0 x*x/(2*(1+x^2))) x:=by
  have R:=root_pos x
  have SQ:=sqrt_pos.mpr R
  have D:=(actual_root_jet x).sqrt R.ne'
  unfold fixedE_h
  apply ((hasDerivAt_const x H0).div D SQ.ne').congr_deriv
  have E:root x^2=1+x^2:=sq_sqrt (by positivity)
  field_simp [R.ne',SQ.ne',show 1+x^2≠0 by positivity]
  rw [sq_sqrt R.le]
  rw [←E]
  ring
theorem actual_fixedE_rho_jet(G H0 x:ℝ):
    HasDerivAt (fixedE_rho G H0) ((fixedE_h H0 x)^3*(2+x^2)/(16*π*G*root x)) x:=by
  have R:=root_pos x
  have E:root x^2=1+x^2:=sq_sqrt (by positivity)
  have J:=((actual_fixedE_h_jet H0 x).fun_pow 3).fun_mul (hasDerivAt_id' x)
  have K:=(J.fun_mul (actual_root_jet x)).div_const (8*π*G)
  unfold fixedE_rho rho
  apply K.congr_deriv
  by_cases g:G=0
  · simp [g]
  · field_simp [g,pi_ne_zero,R.ne',show 1+x^2≠0 by positivity]
    ring_nf
    try rw [show root x^4=(root x^2)^2 by ring]
    rw [E]
    ring
theorem actual_fixedE_diffusion {G H0:ℝ}(gp:0<G)(hp:0<H0)(x:ℝ):
    diffusion G H0 x=(2-x^2)/(4*fixedE_h H0 x*root x):=by
  have H:=fixedE_h_pos hp x
  have R:=root_pos x
  have E:root x^2=1+x^2:=sq_sqrt (by positivity)
  unfold diffusion fixedE_susc
  rw [(actual_beta_derivative x).deriv,(actual_fixedE_rho_jet G H0 x).deriv]
  unfold sigmaQ temp
  field_simp [gp.ne',H.ne',R.ne',pi_ne_zero,show 2+x^2≠0 by positivity]
  <;>ring
theorem diffusion_sign {G H0:ℝ}(gp:0<G)(hp:0<H0)(x:ℝ):
    (0<diffusion G H0 x ↔ x^2<2)∧(diffusion G H0 x=0 ↔ x^2=2):=by
  rw [actual_fixedE_diffusion gp hp]
  have P:0<4*fixedE_h H0 x*root x:=by positivity [fixedE_h_pos hp x,root_pos x]
  rw [div_pos_iff_of_pos_right P,sub_pos,div_eq_zero_iff,or_iff_left P.ne',sub_eq_zero,eq_comm]
  exact ⟨Iff.rfl,Iff.rfl⟩
def diffusionT(T x:ℝ):ℝ:=(2-x^2)/(4*fixedT_h T x*root x)
theorem diffusionT_closed(T x:ℝ):diffusionT T x=(2-x^2)*(2+x^2)/(8*π*T*(1+x^2)):=by
  unfold diffusionT fixedT_h
  by_cases h:T=0
  · simp [h]
  · field_simp [h,pi_ne_zero,(root_pos x).ne',show 2+x^2≠0 by positivity,show 1+x^2≠0 by positivity]
    rw [show root x^2=1+x^2 from sq_sqrt (by positivity)]
    <;>ring
theorem actual_critical_diffusion_scale {T:ℝ}(tp:0<T):
    Tendsto (fun x=>diffusionT T x/(2-x^2)) (𝓝[<] criticalX) (𝓝 (1/(6*π*T))):=by
  let C:=fun x:ℝ=>(2+x^2)/(8*π*T*(1+x^2))
  have H:ContinuousAt C criticalX:=by unfold C;fun_prop (disch:=positivity)
  have E:C criticalX=1/(6*π*T):=by unfold C criticalX;rw [sq_sqrt (by norm_num:0≤(2:ℝ))];ring
  have Q:=H.tendsto.mono_left (show 𝓝[<] criticalX≤𝓝 criticalX from nhdsWithin_le_nhds)
  rw [E] at Q
  have P:∀ᶠ x in 𝓝[<] criticalX,0<x:=nhdsWithin_le_nhds (Ioi_mem_nhds (show 0<criticalX by unfold criticalX;positivity))
  apply Q.congr'
  filter_upwards [self_mem_nhdsWithin,P] with x xu xp
  have X:0<2-x^2:=by unfold criticalX at xu;nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),mul_pos (sub_pos.mpr xu) (show 0<x+sqrt 2 by positivity)]
  rw [diffusionT_closed]
  unfold C
  field_simp [X.ne']
  <;>ring
def modeCharge(D k a t z:ℝ):ℝ:=a*exp (-D*k^2*t)*cos (k*z)
def modeCurrent(D k a t z:ℝ):ℝ:=D*k*a*exp (-D*k^2*t)*sin (k*z)
theorem actual_diffusive_conservation(D k a t z:ℝ):
    deriv (fun s=>modeCharge D k a s z) t+deriv (modeCurrent D k a t) z=0:=by
  unfold modeCharge modeCurrent
  have A:=(((hasDerivAt_id' t).const_mul (-D*k^2)).exp.const_mul a).mul_const (cos (k*z))
  have B:=(((hasDerivAt_id' z).const_mul k).sin).const_mul (D*k*a*exp (-D*k^2*t))
  rw [A.deriv,B.deriv]
  ring
#print axioms actual_fixedE_rho_jet
#print axioms actual_fixedE_diffusion
#print axioms actual_critical_diffusion_scale
end AdS5CFT4.Gauge.STUCritical
