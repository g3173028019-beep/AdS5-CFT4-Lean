import AdS5CFT4.Gauge.HotShearAbsorption
import AdS5CFT4.Gauge.HotShearAction

/-! # Real canonical radial-momentum readout for the constructed mode

Frequency uses e^(−iωv) and H/r = x. The source-normalized ratio Π/f is
computed from the actual areal derivative and the Moduli lane's Einstein
lapse. A real local metric contact term cannot affect its imaginary part. -/
noncomputable section
namespace AdS5CFT4.Gauge.HotShear
open AdS5CFT4.Moduli.Black ShearVolterra Real Complex Filter
open scoped Topology

def freq (L H ω : ℝ) := fourier (ω*L^2/H)
def radialProfile (L H ω r : ℝ) := profile (freq L H ω) (H/r)

/-- This is the kernel-derived EF canonical momentum before the prefactor
1/(16πG₅); its real and imaginary parts use the same original action Hessian. -/
def momentumAt (L H ω x : ℝ) :=
  (area L (H/x):ℂ)*((lapse L H (H/x):ℂ)*deriv (radialProfile L H ω) (H/x) +
    fourier ω*radialProfile L H ω (H/x))

def responseAt (L H G ω x : ℝ) :=
  momentumAt L H ω x /((16*π*G : ℝ):ℂ)/profile (freq L H ω) x

private theorem dr {L H ω x : ℝ} (hH : 0<H) (hx : 0<x) :
    deriv (radialProfile L H ω) (H/x)=(-((x:ℂ)^2)/H)*liftSlope (freq L H ω) x := by
  have nz : H/x≠0 := div_ne_zero hH.ne' hx.ne'
  have hr : H/(H/x)=x := by field_simp
  have ds : HasDerivAt (fun r : ℝ => H/r) (-H/(H/x)^2) (H/x) := by
    apply ((hasDerivAt_const (H/x) H).fun_div (hasDerivAt_id (H/x)) nz).congr_deriv
    simp
  have co := (profile_deriv (freq L H ω) (H/(H/x))).scomp (H/x) ds
  apply HasDerivAt.deriv
  apply co.congr_deriv
  rw [hr,Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hH.ne',Complex.ofReal_ne_zero.mpr hx.ne']

/-- Direct identification of the actual areal normal derivative with the
Volterra flux. Regular at H; no limiting rule at the UV is used. -/
theorem actual_momentum {L H ω x : ℝ} (hL : 0<L) (hH : 0<H) (hx : 0<x) (hx1 : x≤1)
    (small : ‖freq L H ω‖<1/4) :
    momentumAt L H ω x = fourier ω*(area L H:ℂ)*P (freq L H ω) x := by
  have rel := momentum_relation small hx hx1
  have re : H/(H/x)=x := by field_simp
  let s := freq L H ω
  let w := liftSlope s x
  let f := profile s x
  let j := P s x
  have mat : momentumAt L H ω x =
      (area L H:ℂ)/(x:ℂ)^3*
      ((-((H/L^2:ℝ):ℂ))*((1-(x:ℂ)^4)*w)+fourier ω*f) := by
    rw [momentumAt,dr hH hx,radialProfile,re]
    dsimp [w,f,s,area,lapse]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne',Complex.ofReal_ne_zero.mpr hH.ne',
      Complex.ofReal_ne_zero.mpr hx.ne']
  have ph : ((H/L^2:ℝ):ℂ)*s=fourier ω := by
    dsimp [s,freq,fourier]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne',Complex.ofReal_ne_zero.mpr hH.ne']
  rw [mat]
  change (1-(x:ℂ)^4)*w=s*(f-(x:ℂ)^3*j) at rel
  rw [rel,show (-((H/L^2:ℝ):ℂ))*(s*(f-(x:ℂ)^3*j))=
      -(((H/L^2:ℝ):ℂ)*s)*(f-(x:ℂ)^3*j) by ring,ph]
  change _=fourier ω*(area L H:ℂ)*j
  field_simp [Complex.ofReal_ne_zero.mpr hx.ne']; ring

private theorem gamma_id (c ω : ℝ) (hω : ω≠0) (f j : ℂ) (hf : f≠0)
    (E : f.re*j.re+f.im*j.im=1) :
    -((c:ℂ)*fourier ω*j/f).im/ω=c/Complex.normSq f := by
  rw [Complex.div_im]
  simp only [fourier,Complex.mul_im,Complex.mul_re,Complex.neg_im,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,neg_zero,neg_mul,
    mul_zero,zero_mul,mul_one,one_mul,sub_zero,zero_sub,zero_add,add_zero,neg_one_mul,
    neg_neg]
  have nf : Complex.normSq f≠0 := (Complex.normSq_pos.mpr hf).ne'
  field_simp [nf,hω]; linear_combination c*E

theorem cutoff_absorption {L H G ω x : ℝ} (hL : 0<L) (hH : 0<H) (hg : 0<G) (hω : ω≠0)
    (hx : 0<x) (hx1 : x≤1) (small : ‖freq L H ω‖<1/4) :
    -(responseAt L H G ω x).im/ω =
      (area L H/(16*π*G))/Complex.normSq (profile (freq L H ω) x) := by
  let s := freq L H ω
  have hα : ω*L^2/H≠0 := by positivity
  have a := exact_absorption hα small hx hx1
  have nz : profile s x≠0 := by
    have b := profile_bound s ⟨x,hx.le,hx1⟩
    change ‖profile s x - 1‖ ≤ 2*‖s‖ at b
    intro e; rw [e] at b; norm_num at b; change ‖s‖<1/4 at small; linarith
  have z := gamma_id (area L H/(16*π*G)) ω hω (profile s x) (P s x) nz a
  rw [responseAt,actual_momentum hL hH hx hx1 small]
  change -((fourier ω*(area L H:ℂ)*P s x)/((16*π*G:ℝ):ℂ)/profile s x).im/ω=_
  rw [show fourier ω*(area L H:ℂ)*P s x/((16*π*G:ℝ):ℂ) =
    ((area L H/(16*π*G):ℝ):ℂ)*fourier ω*P s x by push_cast; ring]
  exact z

#print axioms actual_momentum
#print axioms cutoff_absorption
end AdS5CFT4.Gauge.HotShear
