import AdS5CFT4.Gauge.CartanWaveForms
/-! The weak-B cross-Cartan static normalizable Lorentzian zero mode.
Unlike an applied chemical-potential source, the boundary potential is
zero. The EF horizon potential is finite and generally nonzero; the
Wilson difference is μ. This is not a regular Euclidean one-form on a
contractible time circle. Work only through O(B); mixing from the induced
longitudinal field in the charge equation is explicitly O(B²). -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanWave
open Filter Real Complex AdS5CFT4.Moduli.Black
open scoped Topology

def av0 (μ H r:ℝ):ℝ:=RCurrent.potential μ H r-μ
def az0 (L H B μ r:ℝ):ℝ:=L^4*B*μ/(2*H^2)*Real.log (1+(H/r)^2)
def C (L g2:ℝ):ℝ:=L/g2

theorem av0_d (μ H:ℝ) {r:ℝ} (hr:0<r):
    HasDerivAt (av0 μ H) (2*μ*H^2/r^3) r :=
  (RCurrent.potential_d μ H hr).sub_const μ

theorem az0_d (L H B μ:ℝ) {r:ℝ} (hh:0<H) (hr:0<r):
    HasDerivAt (az0 L H B μ) (-L^4*B*μ/(r*(r^2+H^2))) r:=by
  have A:HasDerivAt (fun t:ℝ=>H/t) (-H/r^2) r:=by
    apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv
    ring
  have D:HasDerivAt (fun t:ℝ=>1+(H/t)^2) (2*(H/r)*(-H/r^2)) r:=by
    convert (A.pow 2).const_add 1 using 1 <;>norm_num
  have P:0<1+(H/r)^2:=by positivity
  apply (((Real.hasDerivAt_log P.ne').comp r D).const_mul _).congr_deriv
  have S:0<r^2+H^2:=by positivity
  field_simp [hr.ne',hh.ne',P.ne',S.ne']
  <;>ring

theorem boundary_horizon {H:ℝ} (hh:0<H) (L B μ:ℝ):
    av0 μ H H= -μ ∧ az0 L H B μ H=L^4*B*μ/(2*H^2)*Real.log 2 ∧
    Tendsto (av0 μ H) atTop (𝓝 0) ∧ Tendsto (az0 L H B μ) atTop (𝓝 0) :=by
  have t:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have T:= (tendsto_const_nhds (x:=(1:ℝ))).add (t.pow 2)
  have U:Tendsto (fun r:ℝ=>1+(H/r)^2) atTop (𝓝 1):=by simpa using T
  refine ⟨by simp [av0,RCurrent.potential,hh.ne'],by norm_num [az0,hh.ne'],?_,?_⟩
  · have V:av0 μ H=fun r=> -μ*(H/r)^2:=by funext r;unfold av0 RCurrent.potential;ring
    rw [V];simpa using (t.pow 2).const_mul (-μ)
  · have V:=(Real.continuousAt_log (show (1:ℝ)≠0 by norm_num)).tendsto.comp U
    unfold az0;simpa [Function.comp_def] using V.const_mul (L^4*B*μ/(2*H^2))

def charge0 (L H g2 μ r:ℝ):ℂ:=
  -RCurrent.density L g2 r (lapse L H r) ((deriv (av0 μ H) r:ℝ):ℂ) 0 0 .r .v
def current0 (L H g2 B μ r:ℝ):ℂ:=
  -RCurrent.density L g2 r (lapse L H r) 0 ((deriv (az0 L H B μ) r:ℝ):ℂ) 0 .r (.x 0)

/-- The actual Maxwell density and transverse electric normal momentum:
ρ=χμ, J=C B times the Wilson potential between horizon and r.
The Lorentzian mode has zero boundary potential and zero horizon J. -/
theorem actual_zero_flux {L H r:ℝ} (hl:0<L) (hh:0<H) (hr:0<r) {g2:ℝ} (hg:0<g2) (B μ:ℝ):
    charge0 L H g2 μ r=(RCurrent.chi L H g2*μ:ℝ) ∧
    current0 L H g2 B μ r=(C L g2*B*RCurrent.potential μ H r:ℝ):=by
  rw [charge0,current0,(RCurrent.maxwell_rows hl hr ..).1,
    (RCurrent.maxwell_rows hl hr ..).2.1,(av0_d μ H hr).deriv,(az0_d L H B μ hh hr).deriv]
  push_cast
  have S:0<r^2+H^2:=by positivity
  have S':(r:ℂ)^2+(H:ℂ)^2≠0:=by exact_mod_cast S.ne'
  constructor <;> simp only [C,RCurrent.chi,RCurrent.potential,lapse]
  <;> push_cast
  <;> field_simp [ofReal_ne_zero.mpr hl.ne',ofReal_ne_zero.mpr hr.ne',
    ofReal_ne_zero.mpr hh.ne',ofReal_ne_zero.mpr hg.ne',S']
  <;>ring

theorem actual_horizon_UV {L H:ℝ} (hl:0<L) (hh:0<H) {g2:ℝ} (hg:0<g2) (B μ:ℝ):
    current0 L H g2 B μ H=0 ∧
    Tendsto (charge0 L H g2 μ) atTop (𝓝 ((RCurrent.chi L H g2*μ:ℝ):ℂ)) ∧
    Tendsto (current0 L H g2 B μ) atTop (𝓝 ((C L g2*B*μ:ℝ):ℂ)):=by
  refine ⟨?_,?_,?_⟩
  · rw [(actual_zero_flux hl hh hh hg B μ).2]
    simp [RCurrent.potential,hh.ne']
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (actual_zero_flux hl hh hr hg B μ).1.symm
  · have T:=(continuous_ofReal.tendsto (C L g2*B*μ)).comp
      (((RCurrent.static_charge hl hh μ g2).2.1).const_mul (C L g2*B))
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (actual_zero_flux hl hh hr hg B μ).2.symm

/-- Both actual static Maxwell equations, with the cross source
coming from the other charge. The charge residual is exactly quadratic
in B, and radial constraint identically vanishes at s=k=0. -/
theorem zero_mode_residual {L H r:ℝ} (hl:0<L) (hh:0<H) (hr:0<r) {g2:ℝ} (hg:0<g2) (B μ ν:ℝ):
    deriv (current0 L H g2 B μ) r = ((C L g2*B*deriv (av0 μ H) r:ℝ):ℂ) ∧
    deriv (charge0 L H g2 μ) r+((C L g2*B*deriv (az0 L H B ν) r:ℝ):ℂ)=
      ((-C L g2*L^4*ν/(r*(r^2+H^2))*B^2:ℝ):ℂ):=by
  have J0:current0 L H g2 B μ=ᶠ[𝓝 r] (fun t=>((C L g2*B*RCurrent.potential μ H t:ℝ):ℂ)):=by
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact (actual_zero_flux hl hh ht hg B μ).2
  have P0:charge0 L H g2 μ=ᶠ[𝓝 r] (fun _=>((RCurrent.chi L H g2*μ:ℝ):ℂ)):=by
    filter_upwards [eventually_gt_nhds hr] with t ht
    exact (actual_zero_flux hl hh ht hg B μ).1
  constructor
  · rw [J0.deriv_eq,(((RCurrent.potential_d μ H hr).const_mul (C L g2*B)).ofReal_comp).deriv,
      (av0_d μ H hr).deriv]
  · rw [P0.deriv_eq,deriv_const,(az0_d L H B ν hh hr).deriv]
    push_cast;ring
#print axioms boundary_horizon
#print axioms actual_zero_flux
#print axioms actual_horizon_UV
#print axioms zero_mode_residual
end AdS5CFT4.Gauge.CartanWave
