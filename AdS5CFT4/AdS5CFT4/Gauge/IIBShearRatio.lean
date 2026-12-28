import AdS5CFT4.Gauge.IIBShearDC
import AdS5CFT4.Gauge.HotShearViscosity
import AdS5CFT4.Localization.BlackStringDictionary
/-! # First IIB string correction to the planar shear/entropy ratio
Use the stationary retarded jet and true ten-dimensional Wald variation.
An arbitrary differentiable displacement of the Einstein area cancels.
Physical application requires the tree-level Weyl⁴ scheme, the retarded
Dirichlet/ingoing branch and the thermal dictionary. No positivity
extension to arbitrary coupling or truncation-as-an-exact-theory. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization BlackStringProduct BlackStringThermal BlackStringDictionary AdS5CFT4.Moduli.Black Real Filter Set
open scoped Topology
def wald (L H:ℝ):=limUnder (𝓝[>] H) (fun r:ℝ=>deriv (fun t:ℝ=>Lagr 1 (sectionalR L H r+plane t)) 0/2)
theorem wald_value {L H:ℝ} (hl:0<L) (hh:0<H):wald L H=1+60/L^6:=by
  apply Tendsto.limUnder_eq
  have q:=relative_wald_limit hl hh (1:ℝ)
  simp only [mul_one,one_mul] at q
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(true_wald_plane hl hh.le hr 1).deriv];ring
def retardedFirst (L H G E:ℝ):= -(limUnder atTop (stringCurrent L H E (regularCorrection L H E)))/(16*π*G*E)
theorem retarded_value {L H G E:ℝ} (hl:0<L) (hh:0<H) (hg:0<G) (he:E≠0):
    retardedFirst L H G E=((H/L)^3/(16*π*G))*(180/L^6):=by
  have l:Tendsto (stringCurrent L H E (regularCorrection L H E)) atTop (𝓝 (-180*E*H^3/L^9)):=by
    apply (tendsto_const_nhds (x:=-180*E*H^3/L^9)).congr'
    filter_upwards [eventually_gt_atTop H] with r hr;exact (constant_current hl.ne' hh hr E).symm
  rw [retardedFirst,l.limUnder_eq];field_simp [hl.ne',hg.ne',he,pi_ne_zero] <;>ring
theorem derivative_source_absent {L H:ℝ} (hl:0<L) (hh:0<H) (E:ℝ):
    Tendsto (fun r=>deriv (fun t=>fullDensity L H r (pureV L H E r) (pureD L H E r+t)) 0) atTop (𝓝 0):=by
  have l:Tendsto (fun r:ℝ=>(-24*E*H^11/L^9)/r^7) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  apply l.congr';filter_upwards [eventually_gt_atTop H] with r hr;rw [(first_momenta hl.ne' hh hr E).2];ring
def entropyFamily (A:ℝ→ℝ) (L H G γ t:ℝ):=A t/(4*G)+t*γ*((H/L)^3/(4*G))*(wald L H-1)
def shearFamily (A:ℝ→ℝ) (L H G γ E t:ℝ):=A t/(16*π*G)+t*γ*retardedFirst L H G E
/-- A is the area of the *displaced* true branch. No choice of its
derivative (and no uncorrected Hawking-temperature boundary condition)
is smuggled into the argument. -/
theorem ratio_response {L H G E:ℝ} (hl:0<L) (hh:0<H) (hg:0<G) (he:E≠0) (γ a:ℝ) {A:ℝ→ℝ}
    (hA:HasDerivAt A a 0) (base:A 0=(H/L)^3):
    HasDerivAt (fun t:ℝ=>4*π*shearFamily A L H G γ E t/entropyFamily A L H G γ t) (120*γ/L^6) 0:=by
  have x:=hasDerivAt_id' (0:ℝ)
  have DS:=((hA.div_const (4*G)).add ((((x.mul_const γ).mul_const ((H/L)^3/(4*G))).mul_const (wald L H-1))))
  have DE:=((hA.div_const (16*π*G)).add ((x.mul_const γ).mul_const (retardedFirst L H G E)))
  have den:entropyFamily A L H G γ 0≠0:=by simp only [entropyFamily,zero_mul,add_zero,base];positivity
  have D:=((DE.const_mul (4*π)).div DS den)
  apply D.congr_deriv;simp [entropyFamily,shearFamily,base,wald_value hl hh,retarded_value hl hh hg he]
  field_simp [hl.ne',hh.ne',hg.ne',pi_ne_zero] <;>ring
theorem lambda_shear {α L H G E l:ℝ} (ha:0<α) (hl:0<L) (hh:0<H) (hg:0<G) (he:E≠0) (rel:L^4=l*α^2)
    {A:ℝ→ℝ} (a:ℝ) (hA:HasDerivAt A a 0) (base:A 0=(H/L)^3):
    HasDerivAt (fun t:ℝ=>4*π*shearFamily A L H G (gamma α) E t/entropyFamily A L H G (gamma α) t)
        (15*IIBR4Constant.zeta 3/(l*sqrt l)) 0:=by
  apply (ratio_response hl hh hg he (gamma α) a hA base).congr_deriv
  have h:=BlackStringDictionary.lambda_factor ha hl rel
  unfold firstRelative at h;linear_combination 8*h
#print axioms ratio_response
#print axioms lambda_shear
end AdS5CFT4.Gauge.IIBShear
