import AdS5CFT4.Gauge.CoulombDiskBrokenKinetic
/-! Identical positive-frequency absorptive continuum for the eight
broken transverse currents does not imply identical static responses.
Literal selected static profile sech(kz), measured flux and actual
mass-source equation. No inference of longitudinal Goldstone spectrum
or the existence of an isolated zero-frequency pole is made. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskBroken
open Real Set Filter
open AdS5CFT4.Moduli.RGWall.Disk.CB
open AdS5CFT4.Gauge.CoulombDiskCurrent
open scoped Topology
def staticMode(L a z:ℝ):ℝ:=1/Real.cosh (k L a*z)
def staticD(L a z:ℝ):ℝ:= -k L a*Real.sinh (k L a*z)/Real.cosh (k L a*z)^2
theorem actual_static_jet(L a z:ℝ):HasDerivAt (staticMode L a) (staticD L a z) z:=by
  unfold staticMode staticD
  simp only [one_div]
  apply ((((hasDerivAt_id' z).const_mul (k L a)).cosh).inv (Real.cosh_pos _).ne').congr_deriv
  simp <;>ring
theorem actual_static_source(L a:ℝ):
    Tendsto (staticMode L a) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have E:staticMode L a 0=1:=by simp [staticMode]
  rw [←E]
  exact (actual_static_jet L a 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
theorem actual_static_momentum {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    W L a (-1) z*deriv (staticMode L a) z= -k L a*a/L*staticMode L a z:=by
  rw [actual_weight hl ha hz,(actual_static_jet L a z).deriv]
  unfold staticMode staticD
  field_simp [(Real.cosh_pos (k L a*z)).ne',(Real.sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)).ne',hl.ne'] <;>ring
theorem actual_static_mass_source {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    HasDerivAt (fun v=>W L a (-1) v*deriv (staticMode L a) v)
      (W L a (-1) z*(radialScale L a z^2*massSq L (xc L a z))*staticMode L a z) z:=by
  have E:(fun v=>W L a (-1) v*deriv (staticMode L a) v)=ᶠ[𝓝 z]
        fun v=> -k L a*a/L*staticMode L a v:=(eventually_gt_nhds hz).mono fun v hv=>actual_static_momentum hl ha hv
  apply (((actual_static_jet L a z).const_mul (-k L a*a/L)).congr_of_eventuallyEq E).congr_deriv
  rw [actual_weight hl ha hz,actual_mass_weight hl ha hz]
  unfold staticD staticMode
  field_simp [(Real.cosh_pos (k L a*z)).ne',(Real.sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)).ne',hl.ne'] <;>ring
theorem actual_static_UV_flux {L a:ℝ}(hl:0<L)(ha:0<a):
    Tendsto (fun z=>W L a (-1) z*deriv (staticMode L a) z) (𝓝[>] (0:ℝ))
      (𝓝 (-k L a*a/L)):=by
  have E:=(actual_static_source L a).const_mul (-k L a*a/L)
  simp only [mul_one] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (actual_static_momentum hl ha hz).symm
theorem actual_static_measured_density {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    W L a (-1) z*staticMode L a z^2=W L a 2 z:=by
  rw [actual_weight hl ha hz,(explicit_weights hl ha hz).1]
  unfold staticMode
  field_simp [(Real.cosh_pos (k L a*z)).ne',(Real.sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)).ne',hl.ne'] <;>ring
theorem actual_static_IR {L a:ℝ}(hl:0<L)(ha:0<a):
    Tendsto (staticMode L a) atTop (𝓝 0):=by
  have K:Tendsto (fun z:ℝ=>k L a*z) atTop atTop:=(tendsto_const_mul_atTop_of_pos (kpos hl ha)).mpr tendsto_id
  have en:=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp K)
  have ep:=tendsto_exp_atTop.comp K
  have C:Tendsto (fun z:ℝ=>cosh (k L a*z)) atTop atTop:=by
    have J:=(ep.atTop_add en).atTop_mul_const (show 0<(1:ℝ)/2 by norm_num)
    simpa [cosh_eq,div_eq_mul_inv,mul_comm,Function.comp_def] using J
  change Tendsto (fun z=>1/cosh (k L a*z)) atTop (𝓝 0)
  simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp C
#print axioms actual_static_mass_source
#print axioms actual_static_UV_flux
#print axioms actual_static_measured_density
#print axioms actual_static_IR
end AdS5CFT4.Gauge.CoulombDiskBroken
