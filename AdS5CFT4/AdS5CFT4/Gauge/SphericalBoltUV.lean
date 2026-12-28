import AdS5CFT4.Gauge.SphericalBoltTangent
/-! At the *minimum* Schwarzschild–AdS5 temperature the
genuine 2π bolt-angle family has zero first variation of
the physical circle period. Work at a fixed compactifying
coordinate z=1/ρ (not an H-dependent cutoff), compute the
actual metric jets and their boundary limits. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalBolt
open Real Filter Set
open AdS5CFT4.Moduli.Global (F mass temperature)
open scoped Topology
def kJet(L h:ℝ):ℝ:=2/L^2-1/h^2
theorem kappa_jet {L h:ℝ}(hp:0<h):HasDerivAt (kappa L) (kJet L h) h:=by
  unfold kappa kJet
  have J:=((hasDerivAt_const h (1:ℝ)).div (hasDerivAt_id' h) hp.ne')
  apply (J.add (((hasDerivAt_id' h).const_mul 2).div_const (L^2))).congr_deriv
  simp;ring
theorem actual_turning_kappa {L h:ℝ}(lp:0<L)(hp:0<h)(C:L^2=2*h^2):
    HasDerivAt (kappa L) 0 h:=by
  convert kappa_jet (L:=L) hp using 1
  unfold kJet
  rw [C]
  field_simp <;>ring
def beta(L h:ℝ):ℝ:=2*Real.pi/kappa L h
theorem true_bolt_period {L h:ℝ}(lp:0<L)(hp:0<h):beta L h=(temperature L h)⁻¹:=by
  unfold beta
  rw [(surface_gravity lp hp).2]
  have T:0<temperature L h:=by unfold temperature;positivity
  field_simp [Real.pi_ne_zero,T.ne']
theorem actual_fixed_beta {L h:ℝ}(lp:0<L)(hp:0<h)(C:L^2=2*h^2):
    HasDerivAt (beta L) 0 h:=by
  unfold beta
  apply ((hasDerivAt_const h (2*Real.pi)).div (actual_turning_kappa lp hp C) (kappa_pos lp hp).ne').congr_deriv
  simp
def UVn(L h z:ℝ):ℝ:=L^4*h^2*(1+D L h*z^2)
def UVnd(L h z:ℝ):ℝ:=L^4*(2*h*(1+D L h*z^2)+4*h^3*z^2)
def UVd(L h z:ℝ):ℝ:=D L h^2*(1+h^2*z^2)
def UVdd(L h z:ℝ):ℝ:=8*h*D L h*(1+h^2*z^2)+2*h*z^2*(D L h)^2
def UVtime(L h z:ℝ):ℝ:=UVn L h z/UVd L h z
def UVjet(L h z:ℝ):ℝ:=(UVnd L h z*UVd L h z-UVn L h z*UVdd L h z)/(UVd L h z)^2
theorem UVd_pos {L:ℝ}(lp:0<L)(h z:ℝ):0<UVd L h z:=by unfold UVd D;positivity
theorem UVn_jet(L h z:ℝ):HasDerivAt (fun t=>UVn L t z) (UVnd L h z) h:=by
  unfold UVn UVnd
  apply ((((hasDerivAt_id' h).pow 2).const_mul (L^4)).mul
    (((D_jet L h).mul_const (z^2)).const_add 1)).congr_deriv
  simp;ring
theorem UVd_jet(L h z:ℝ):HasDerivAt (fun t=>UVd L t z) (UVdd L h z) h:=by
  unfold UVd UVdd
  apply (((D_jet L h).pow 2).mul ((((hasDerivAt_id' h).pow 2).mul_const (z^2)).const_add 1)).congr_deriv
  simp;ring
theorem UVtime_jet {L:ℝ}(lp:0<L)(h z:ℝ):HasDerivAt (fun t=>UVtime L t z) (UVjet L h z) h:=
  (UVn_jet L h z).fun_div (UVd_jet L h z) (UVd_pos lp h z).ne'
theorem actual_compact_bolt_time {L h z:ℝ}(lp:0<L)(hp:0<h)(zp:0<z):
    L^2*B L h (1/z^2)=UVtime L h z:=by
  have dp:=d_pos lp h
  unfold B UVtime UVn UVd
  field_simp [dp.ne',zp.ne',show h^2+1/z^2≠0 by positivity,show 1+h^2*z^2≠0 by positivity]
  <;>ring
theorem UV_boundary_value {L h:ℝ}(lp:0<L)(hp:0<h):
    UVtime L h 0=1/(kappa L h)^2:=by
  rw [actual_kappa lp hp]
  unfold UVtime UVn UVd
  simp only [zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,mul_zero,add_zero,mul_one]
  field_simp [(d_pos lp h).ne',hp.ne',lp.ne'] <;>ring
theorem actual_critical_boundary_jet {L h:ℝ}(lp:0<L)(hp:0<h)(C:L^2=2*h^2):
    UVjet L h 0=0:=by
  unfold UVjet UVnd UVd UVn UVdd D
  simp only [zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,mul_zero,add_zero,zero_add,mul_one]
  rw [C]
  ring_nf
theorem UVjet_continuous {L:ℝ}(lp:0<L)(h:ℝ):Continuous (UVjet L h):=by
  have A:Continuous (UVn L h):=by unfold UVn;fun_prop
  have B:Continuous (UVnd L h):=by unfold UVnd;fun_prop
  have C:Continuous (UVd L h):=by unfold UVd;fun_prop
  have E:Continuous (UVdd L h):=by unfold UVdd;fun_prop
  exact ((B.mul C).sub (A.mul E)).div (C.pow 2) (fun z=>pow_ne_zero _ (UVd_pos lp h z).ne')
theorem actual_UV_zero_time_source {L h:ℝ}(lp:0<L)(hp:0<h)(C:L^2=2*h^2):
    Tendsto (fun z:ℝ=>deriv (fun t=>L^2*B L t (1/z^2)) h) (𝓝[>] 0) (𝓝 0):=by
  have E: Tendsto (UVjet L h) (𝓝[>] (0:ℝ)) (𝓝 (UVjet L h 0)):=
    (UVjet_continuous lp h).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [actual_critical_boundary_jet lp hp C] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0<z at hz
  have A:(fun t=>L^2*B L t (1/z^2))=ᶠ[𝓝 h](fun t=>UVtime L t z):=by
    filter_upwards [eventually_gt_nhds hp] with t ht
    exact actual_compact_bolt_time lp ht hz
  rw [A.deriv_eq,(UVtime_jet lp h z).deriv]
theorem actual_UV_zero_sphere_source (L h:ℝ):
    Tendsto (fun z:ℝ=>deriv (fun t:ℝ=>L^2*(1+t^2*z^2)) h) (𝓝[>] 0) (𝓝 0):=by
  have E:∀z:ℝ,deriv (fun t:ℝ=>L^2*(1+t^2*z^2)) h=2*L^2*h*z^2:=by
    intro z
    have J:=((((hasDerivAt_id' h).pow 2).mul_const (z^2)).const_add 1).const_mul (L^2)
    have D:HasDerivAt (fun t:ℝ=>L^2*(1+t^2*z^2)) (2*L^2*h*z^2) h:=by
      apply J.congr_deriv
      simp;ring
    exact D.deriv
  simp_rw [E]
  have C:Continuous (fun z:ℝ=>2*L^2*h*z^2):=by fun_prop
  simpa using (C.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
#print axioms actual_fixed_beta
#print axioms actual_UV_zero_time_source
#print axioms actual_UV_zero_sphere_source
end AdS5CFT4.Gauge.SphericalBolt
