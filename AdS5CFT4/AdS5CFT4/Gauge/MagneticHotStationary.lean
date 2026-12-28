import AdS5CFT4.Gauge.MagneticHotPolarization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! # Constructing the sourced homogeneous stationary shear
H(t,r)=Et+u(r). Its mixed Einstein equation is the conservation of
n K u'. K=z³ for the longitudinal polarization and K=zw² in-plane.
The normalizable radial profile is constructed, not supplied. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticShear
open MagneticHot Real MeasureTheory Filter Set
open scoped Topology Interval
def primitive (F:ℝ→ℝ) (r:ℝ):=∫s in (1:ℝ)..r,F s
theorem in_interval {r s:ℝ} (p:0<r) (q:s∈uIcc 1 r):0<s:=lt_of_lt_of_le (lt_min zero_lt_one p) q.1
theorem ij {F:ℝ→ℝ} (C:ContinuousOn F (Ioi 0)) {r:ℝ} (p:0<r):IntervalIntegrable F volume 1 r:=
  (C.mono (fun _ hs=>in_interval p hs)).intervalIntegrable
theorem primitive_jet {F:ℝ→ℝ} (C:ContinuousOn F (Ioi 0)) {r:ℝ} (p:0<r):HasDerivAt (primitive F) (F r) r:=
  intervalIntegral.integral_hasDerivAt_right (ij C p) (C.stronglyMeasurableAtFilter isOpen_Ioi r p) (C.continuousAt (Ioi_mem_nhds p))
def rate (c:Channel) (m:Warp) (E r:ℝ):=E*k c m 0/(m.n r*k c m r)
theorem rate_cont {m:Warp} {B:ℝ} (h:OnShell m B) (c:Channel) (E:ℝ):ContinuousOn (rate c m E) (Ioi 0):=by
  intro t ht;obtain ⟨n,z,w⟩:=h.positive t ht;obtain ⟨N,Z,W⟩:=h.jets t ht
  exact (continuousAt_const.div (N.continuousAt.mul (kj c Z W).continuousAt) (mul_pos n (kpos c z w)).ne').continuousWithinAt

theorem rate_UV {m:Warp} (u:UV m) (c:Channel) (E:ℝ):
    Tendsto (fun t=>rate c m E t*exp (4*t)) atTop (𝓝 (E*k c m 0/(u.n*kUV c u))):=by
  apply ((tendsto_const_nhds (x:=E*k c m 0)).div (u.lapse.mul (kUVlimit c u)) (mul_pos u.npos (kUVpos c u)).ne').congr'
  exact Eventually.of_forall fun t=>by
    change E*k c m 0/((m.n t/exp t)*(k c m t/(exp t)^3))=rate c m E t*exp (4*t)
    rw [show exp (4*t)=(exp t)^4 by rw [←Real.exp_nat_mul];norm_num];unfold rate
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_pow];ring

theorem profile_limit {m:Warp} {B:ℝ} (h:OnShell m B) (u:UV m) (c:Channel) (E:ℝ):
    Tendsto (primitive (rate c m E)) atTop (𝓝 (limUnder atTop (primitive (rate c m E)))):=by
  let A:=|E*k c m 0/(u.n*kUV c u)|+1
  have F:∀ᶠt:ℝ in atTop,|rate c m E t*exp (4*t)|<A:=(rate_UV u c E).abs.eventually (gt_mem_nhds (by dsimp [A];linarith))
  obtain ⟨a,bd⟩:=eventually_atTop.mp F
  let b:=max 1 a
  have p {x:ℝ} (hx:b<x):0<x:=(zero_lt_one.trans_le (le_max_left _ _)).trans hx
  have I:IntegrableOn (rate c m E) (Ioi b):=by
    apply ((integrableOn_exp_mul_Ioi (by norm_num:-(4:ℝ)<0) b).const_mul A).mono'
    · exact ((rate_cont h c E).mono (fun _ hx=>p hx)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have H:=bd t ((le_max_right 1 a).trans ht.le)
      rw [abs_mul,abs_of_pos (exp_pos _)] at H
      change ‖rate c m E t‖≤A*exp (-4*t)
      rw [Real.norm_eq_abs,show -4*t= -(4*t) by ring,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
      exact H.le
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t ht=>primitive_jet (rate_cont h c E) (p ht)) I

def profile (c:Channel) (m:Warp) (E r:ℝ):=primitive (rate c m E) r-limUnder atTop (primitive (rate c m E))
theorem profile_normalizable {m:Warp} {B:ℝ} (h:OnShell m B) (u:UV m) (c:Channel) (E:ℝ):
    Tendsto (profile c m E) atTop (𝓝 0):=by
  unfold profile
  have S:=(profile_limit h u c E).sub_const (limUnder atTop (primitive (rate c m E)))
  rw [sub_self] at S;exact S
theorem profile_jet {m:Warp} {B r:ℝ} (h:OnShell m B) (pr:0<r) (c:Channel) (E:ℝ):
    HasDerivAt (profile c m E) (rate c m E r) r:=(primitive_jet (rate_cont h c E) pr).sub_const _
theorem profile_flux {m:Warp} {B r:ℝ} (h:OnShell m B) (pr:0<r) (c:Channel) (E:ℝ):
    flux m c (profile c m E) r=E*k c m 0:=by
  obtain ⟨n,z,w⟩:=h.positive r pr
  rw [flux,(profile_jet h pr c E).deriv];unfold rate;field_simp [n.ne',(kpos c z w).ne']
#print axioms rate_UV
#print axioms profile_normalizable
#print axioms profile_flux
end AdS5CFT4.Gauge.MagneticShear
