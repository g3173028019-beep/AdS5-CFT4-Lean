import AdS5CFT4.Moduli.D3StaticLoveLogLimit
import AdS5CFT4.SUSY.PositiveGaussKernels

/-! A genuine horizon-regular ℓ=2 solution on the entire exterior.
A bounded argument q=1−B/r⁴ makes the Gauss expansion converge at
every finite exterior radius, without an assumed analytic continuation. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Real Filter Set
open scoped Topology ENNReal
open AdS5CFT4.SUSY.Blocks

def logGauss:ScalarSeries:=gauss (-1/2) (-1/2) 1
def g0(q:ℝ):ℝ:=(logGauss.sum (q:ℂ)).re
def g1(q:ℝ):ℝ:=((AdS5CFT4.SUSY.Blocks.slope logGauss).sum (q:ℂ)).re
def g2(q:ℝ):ℝ:=((AdS5CFT4.SUSY.Blocks.slope (AdS5CFT4.SUSY.Blocks.slope logGauss)).sum (q:ℂ)).re

theorem log_regular:Regular (1:ℂ):=by
  intro n hn
  have E:=congrArg Complex.re hn
  simp at E
  linarith [show 0≤(n:ℝ) by positivity]

theorem log_radius:1≤logGauss.radius:=gauss_radius _ _ _ log_regular

theorem g_jets {q:ℝ}(hq:|q|<1):
    HasDerivAt g0 (g1 q) q ∧ HasDerivAt g1 (g2 q) q:=by
  have R:‖(q:ℂ)‖ₑ<1:=by
    have H:‖(q:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs] using hq
    exact ENNReal.coe_lt_coe.mpr (show ‖(q:ℂ)‖₊<1 from H)
  have H:=R.trans_le log_radius
  exact ⟨(slope_deriv logGauss H).real_of_complex,
    (slope_deriv (AdS5CFT4.SUSY.Blocks.slope logGauss) (H.trans_le (slope_radius logGauss))).real_of_complex⟩

theorem g_ode {q:ℝ}(hq:|q|<1):q*(1-q)*g2 q+g1 q-g0 q/4=0:=by
  have R:‖(q:ℂ)‖ₑ<1:=by
    have H:‖(q:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs] using hq
    exact ENNReal.coe_lt_coe.mpr (show ‖(q:ℂ)‖₊<1 from H)
  have E:=gauss_ode (-1/2) (-1/2) 1 log_regular R
  change (q:ℂ)*(1-q)*(AdS5CFT4.SUSY.Blocks.slope (AdS5CFT4.SUSY.Blocks.slope logGauss)).sum (q:ℂ)+
    (1-((-1/2:ℂ)+(-1/2)+1)*(q:ℂ))*(AdS5CFT4.SUSY.Blocks.slope logGauss).sum (q:ℂ)-(-1/2)*(-1/2)*logGauss.sum (q:ℂ)=0 at E
  rw [show (-1/2:ℂ)+(-1/2)+1=0 by norm_num,show (-1/2:ℂ)*(-1/2)=1/4 by norm_num] at E
  have H:=congrArg Complex.re E
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.div_re] at H
  unfold g0 g1 g2
  linarith only [H]

def logArg(B r:ℝ):ℝ:=1-B/r^4
def regularLogMode(B r:ℝ):ℝ:=r^2*g0 (logArg B r)
def regularLogSlope(B r:ℝ):ℝ:=2*r*g0 (logArg B r)+4*B/r^3*g1 (logArg B r)
def regularLogSecond(B r:ℝ):ℝ:=2*g0 (logArg B r)-4*B/r^4*g1 (logArg B r)+
    16*B^2/r^8*g2 (logArg B r)

theorem logArg_jet (B:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (logArg B) (4*B/r^5) r:=by
  have D:=(hasDerivAt_const r B).div (hasDerivAt_pow 4 r) (pow_ne_zero 4 rp.ne')
  apply ((hasDerivAt_const r (1:ℝ)).sub D).congr_deriv
  field_simp [rp.ne']
  ring

theorem logArg_disk {h r:ℝ}(hp:0<h)(hr:h≤r): |logArg (h^4) r|<1:=by
  unfold logArg
  have rp:=hp.trans_le hr
  have A:0<h^4/r^4:=by positivity
  have B:h^4/r^4≤1:=(div_le_one (pow_pos rp 4)).mpr (pow_le_pow_left₀ hp.le hr 4)
  rw [abs_of_nonneg (sub_nonneg.mpr B)]
  linarith

theorem regular_log_jet (B:ℝ){r:ℝ}(rp:0<r)(hq:|logArg B r|<1):
    HasDerivAt (regularLogMode B) (regularLogSlope B r) r:=by
  have D:=(g_jets hq).1.comp r (logArg_jet B rp)
  apply ((hasDerivAt_pow 2 r).mul D).congr_deriv
  unfold regularLogSlope
  simp only [Function.comp_apply,id_eq,Pi.div_apply]
  field_simp [rp.ne']
  ring

theorem regular_log_slope_jet (B:ℝ){r:ℝ}(rp:0<r)(hq:|logArg B r|<1):
    HasDerivAt (regularLogSlope B) (regularLogSecond B r) r:=by
  have D:=(g_jets hq).1.comp r (logArg_jet B rp)
  have E:=(g_jets hq).2.comp r (logArg_jet B rp)
  have J:=(hasDerivAt_const r (4*B)).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 rp.ne')
  apply ((((hasDerivAt_id r).const_mul 2).mul D).add (J.mul E)).congr_deriv
  unfold regularLogSecond
  simp only [Function.comp_apply,id_eq,Pi.div_apply]
  field_simp [rp.ne']
  ring

theorem regular_log_op (B:ℝ){r:ℝ}(rp:0<r)(hq:|logArg B r|<1):
    scalarOp2 B r (regularLogMode B r) (regularLogSlope B r) (regularLogSecond B r)=0:=by
  have E:=g_ode hq
  unfold logArg at E
  unfold scalarOp2 p regularLogMode regularLogSlope regularLogSecond logArg
  field_simp [rp.ne'] at E ⊢
  linear_combination 4*B*E

theorem actual_horizon_log_mode {h r:ℝ}(hp:0<h)(hr:h<r):
    residual 2 (h^4) (fun s=>(regularLogMode (h^4) s:ℂ)) r=0:=by
  have E:(fun s=>(p (h^4) s:ℂ)*deriv (fun s=>(regularLogMode (h^4) s:ℂ)) s)=ᶠ[𝓝 r]
      (fun s=>((p (h^4) s*regularLogSlope (h^4) s:ℝ):ℂ)):=by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [(regular_log_jet (h^4) (hp.trans hs) (logArg_disk hp hs.le)).ofReal_comp.deriv]
    push_cast
    rfl
  have P:HasDerivAt (p (h^4)) (5*r^4-h^4) r:=by
    unfold p
    convert (hasDerivAt_pow 5 r).sub ((hasDerivAt_id r).const_mul (h^4)) using 1
    <;>norm_num
    funext s;rfl
  have F:=(P.mul (regular_log_slope_jet (h^4) (hp.trans hr) (logArg_disk hp hr.le))).ofReal_comp
  change HasDerivAt (fun s=>((p (h^4) s*regularLogSlope (h^4) s:ℝ):ℂ)) _ r at F
  unfold residual
  rw [E.deriv_eq,F.deriv]
  have Z:=congrArg Complex.ofReal (regular_log_op (h^4) (hp.trans hr) (logArg_disk hp hr.le))
  unfold scalarOp2 at Z
  push_cast at Z ⊢
  linear_combination Z

theorem log_horizon_value {h:ℝ}(hp:0<h):
    regularLogMode (h^4) h=h^2:=by
  unfold regularLogMode logArg g0
  rw [div_self (pow_ne_zero 4 hp.ne'),sub_self]
  norm_num [logGauss,gauss_normalization]

#print axioms g_ode
#print axioms actual_horizon_log_mode
#print axioms log_horizon_value
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
