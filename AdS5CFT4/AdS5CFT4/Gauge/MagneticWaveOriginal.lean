import AdS5CFT4.Gauge.MagneticWaveRadial
import AdS5CFT4.Gauge.MagneticHotIngoing
/-! # The actual uncompactified Fourier field satisfies the Einstein shear equation
Restoring the null ingoing phase e^{s r*}, the two genuine proper-radius
rows are n K U'=Π and Π'=s² K U/n. This is the original mixed radial
Einstein operator in divergence form; it is not imposed on an auxiliary wave. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear.Compact
open MagneticHot ShearVolterra Set Filter
open scoped Topology
def chart (r:ℝ):=Real.exp (-r)
def phase (m:Warp) (s:ℂ) (r:ℝ):=Complex.exp (s*(tortoise m r:ℂ))
def radialField (m:Warp) (C:Coeff) (s:ℂ) (r:ℝ):=phase m s r*mode C s (chart r)
def radialMomentum (m:Warp) (C:Coeff) (s:ℂ) (r:ℝ):=phase m s r*(s*mom C s (chart r))
theorem chartPos (r:ℝ):0<chart r:=Real.exp_pos _
theorem chartLt {r:ℝ} (p:0<r):chart r<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p)
theorem chartInv (r:ℝ):rho (chart r)=r:=by simp [rho,chart]
theorem chartD (r:ℝ):HasDerivAt chart (-(chart r)) r:=by unfold chart;simpa only [Function.comp_def,mul_neg,mul_one] using (Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id' r).fun_neg
theorem phaseD {m:Warp} {B r:ℝ} (bg:OnShell m B) (pr:0<r) (s:ℂ):
    HasDerivAt (phase m s) (phase m s r*s/(m.n r:ℂ)) r:=by
  have d:=((primitive_jet (inverse_cont bg) pr).ofReal_comp).const_mul s
  apply d.cexp.congr_deriv;unfold phase tortoise;push_cast;ring
private theorem drf (C:Coeff) (s:ℂ) (r:ℝ):
    HasDerivAt (fun t=>mode C s (chart t)) (-(chart r:ℂ)*wf C s (chart r)) r:=by
  apply ((modeD C s (chart r)).scomp r (chartD r)).congr_deriv
  simp
private theorem drp {m:Warp} {B r:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (pr:0<r) (s:ℂ):
    let C:=coeff bg H u c
    HasDerivAt (fun t=>mom C s (chart t)) ((chart r:ℂ)*(k c m r:ℂ)*wf C s (chart r)) r:=by
  let C:=coeff bg H u c
  have d:=momD C s (chartPos r) (chartLt pr).le;rw [weighted_eq bg H u c (chartPos r) (chartLt pr),chartInv] at d
  apply (d.scomp r (chartD r)).congr_deriv;simp [smul_eq_mul];ring
theorem original_rows {m:Warp} {B r:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (pr:0<r) {s:ℂ}
    (small:Near (coeff bg H u c) s):let C:=coeff bg H u c
    HasDerivAt (radialField m C s) (radialMomentum m C s r/(m.n r*k c m r:ℂ)) r ∧
    HasDerivAt (radialMomentum m C s) (s^2*(k c m r:ℂ)/(m.n r:ℂ)*radialField m C s r) r:=by
  let C:=coeff bg H u c
  have E:=constitutive bg H u c (chartPos r) (chartLt pr) small;rw [chartInv] at E
  obtain ⟨n,z,w⟩:=bg.positive _ pr
  have N:=Complex.ofReal_ne_zero.mpr n.ne';have K:=Complex.ofReal_ne_zero.mpr (kpos c z w).ne'
  constructor
  · apply ((phaseD bg pr s).fun_mul (drf C s r)).congr_deriv
    unfold radialMomentum;field_simp [N,K];linear_combination -phase m s r*E
  · apply ((phaseD bg pr s).fun_mul ((drp bg H u c pr s).const_mul s)).congr_deriv
    unfold radialField;field_simp [N];linear_combination phase m s r*s*E
theorem original_divergence {m:Warp} {B r:ℝ} (bg:OnShell m B) (H:Horizon m) (u:UV m) (c:Channel) (pr:0<r) {s:ℂ}
    (small:Near (coeff bg H u c) s):let C:=coeff bg H u c
    HasDerivAt (fun t=>(m.n t:ℂ)*k c m t*deriv (radialField m C s) t)
      (s^2*(k c m r:ℂ)/(m.n r:ℂ)*radialField m C s r) r:=by
  apply (original_rows bg H u c pr small).2.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds pr] with t p
  rw [(original_rows bg H u c p small).1.deriv]
  obtain ⟨n,z,w⟩:=bg.positive t p
  field_simp [Complex.ofReal_ne_zero.mpr n.ne',Complex.ofReal_ne_zero.mpr (kpos c z w).ne']
#print axioms original_divergence
end AdS5CFT4.Gauge.MagneticShear.Compact
