import AdS5CFT4.Gauge.AxionPlasmaShear
import AdS5CFT4.Gauge.AxionPlasmaSign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Selected real stationary shear response at the actual
anisotropic horizon. The standard EH KK kinetic input and
holographic canonical-momentum/ingoing zero-frequency readout
are kept explicit; this does not establish a full frequency
Kubo theorem or nonlinear background existence.
The transverse and longitudinal channels use the actual
different metric ratios. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Set Filter MeasureTheory AdS5CFT4.Gauge.MagneticHot
open scoped Topology Interval
inductive Pol where | parallel | transverse
def horizonK(c:Pol)(m:Warp)(r:ℝ):ℝ:=
  match c with
  | .parallel=>m.w r^4/m.z r
  | .transverse=>m.z r*(m.w r)^2
def weight(c:Pol)(m:Warp)(r:ℝ):ℝ:=m.n r*horizonK c m r
theorem actual_polarizations {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)(ψ v p:ℝ):
    Shear.density (m.n r) (m.z r) (m.w r) (m.w r) ψ v p=
      -(weight .parallel m r)/2*(p^2-v^2/(m.n r)^2) ∧
    Shear.density (m.n r) (m.w r) (m.w r) (m.z r) ψ v p=
      -(weight .transverse m r)/2*(p^2-v^2/(m.n r)^2):=by
  obtain ⟨N,Z,W⟩:=reg.positive r rp
  rw [Shear.actual_shear_density N Z W W,Shear.actual_shear_density N W W Z]
  unfold weight horizonK
  constructor <;>field_simp [N.ne',Z.ne',W.ne'] <;>ring
theorem horizonK_pos {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)(c:Pol):0<horizonK c m r:=by
  obtain ⟨n,z,w⟩:=reg.positive r rp
  cases c <;>unfold horizonK <;>positivity
theorem weight_pos {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)(c:Pol):0<weight c m r:=
  mul_pos (reg.positive r rp).1 (horizonK_pos reg rp c)
theorem horizonK_cont {m:Warp}{φ:ℝ→ℝ}(b:Boundary m φ)(c:Pol):
    0<horizonK c m 0 ∧ ContinuousAt (horizonK c m) 0:=by
  obtain ⟨z,w,_⟩:=b.horizon.positive
  obtain ⟨N,Z,W⟩:=b.horizon.regular
  cases c
  · exact ⟨div_pos (by positivity) z, (W.continuousAt.pow 4).div Z.continuousAt z.ne'⟩
  · exact ⟨mul_pos z (by positivity),Z.continuousAt.mul (W.continuousAt.pow 2)⟩
theorem weight_cont {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)(c:Pol):ContinuousAt (weight c m) r:=by
  obtain ⟨n,z,w⟩:=reg.positive r rp
  obtain ⟨N,Z,W,_⟩:=reg.jets r rp
  unfold weight
  cases c
  · exact N.continuousAt.mul ((W.continuousAt.pow 4).div Z.continuousAt z.ne')
  · exact N.continuousAt.mul (Z.continuousAt.mul (W.continuousAt.pow 2))
def profile(c:Pol)(m:Warp)(E r:ℝ):ℝ:=
  ∫s in (1:ℝ)..r,E*horizonK c m 0/weight c m s
theorem profile_jet {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)(c:Pol)(E:ℝ):
    HasDerivAt (profile c m E) (E*horizonK c m 0/weight c m r) r:=by
  have C:ContinuousOn (fun s=>E*horizonK c m 0/weight c m s) (Ioi 0):=by
    intro s sp
    exact (continuousAt_const.div (weight_cont reg sp c) (weight_pos reg sp c).ne').continuousWithinAt
  have I:ContinuousOn (fun s=>E*horizonK c m 0/weight c m s) (uIcc 1 r):=
    C.mono (by intro s sp;have Q:=sp.1;exact (lt_min zero_lt_one rp).trans_le Q)
  have P:ContinuousAt (fun s=>E*horizonK c m 0/weight c m s) r:=
    continuousAt_const.div (weight_cont reg rp c) (weight_pos reg rp c).ne'
  exact intervalIntegral.integral_hasDerivAt_right I.intervalIntegrable (C.stronglyMeasurableAtFilter isOpen_Ioi r rp) P
theorem actual_profile_flux {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r)(c:Pol)(E:ℝ):
    weight c m r*deriv (profile c m E) r=E*horizonK c m 0:=by
  rw [(profile_jet reg rp c E).deriv]
  field_simp [(weight_pos reg rp c).ne']
theorem actual_infalling_rate {m:Warp}{φ:ℝ→ℝ}(reg:Regular m φ)(b:Boundary m φ)(c:Pol)(E:ℝ):
    Tendsto (fun r=>m.n r*deriv (profile c m E) r) (𝓝[>] 0) (𝓝 E):=by
  obtain ⟨P,C⟩:=horizonK_cont b c
  have U:Tendsto (fun r=>E*horizonK c m 0/horizonK c m r) (𝓝[>] 0) (𝓝 E):=by
    have T:Tendsto (fun r=>E*horizonK c m 0/horizonK c m r) (𝓝[>] 0) (𝓝 (E*horizonK c m 0/horizonK c m 0)):=
      (tendsto_const_nhds (x:=E*horizonK c m 0)).div (C.tendsto.mono_left nhdsWithin_le_nhds) P.ne'
    simpa [P.ne'] using T
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with r rp
  rw [(profile_jet reg rp c E).deriv,weight]
  field_simp [(reg.positive r rp).1.ne',(horizonK_pos reg rp c).ne']
def entropy(m:Warp)(G:ℝ):ℝ:=m.z 0*(m.w 0)^2/(4*G)
def eta(m:Warp)(c:Pol)(G:ℝ):ℝ:=horizonK c m 0/(16*Real.pi*G)
theorem physical_readout {m:Warp}{φ:ℝ→ℝ}{r G:ℝ}(reg:Regular m φ)(rp:0<r)(gp:0<G)(c:Pol)(E:ℝ):
    weight c m r*deriv (profile c m E) r/(16*Real.pi*G)=eta m c G*E:=by
  rw [actual_profile_flux reg rp c E]
  unfold eta;ring
theorem actual_aniso_viscosities {L a G:ℝ}{m:Warp}{φ:ℝ→ℝ}
    (h:OnShell L m φ a)(b:Boundary m φ)(gp:0<G):
    eta m .transverse G/entropy m G=1/(4*Real.pi) ∧
    eta m .parallel G/entropy m G=exp (φ 0)/(4*Real.pi):=by
  obtain ⟨z,w,_⟩:=b.horizon.positive
  have H:=exact_horizon_ratio h b
  unfold eta entropy horizonK
  constructor
  · field_simp [gp.ne',z.ne',w.ne',Real.pi_ne_zero] <;>norm_num
  · rw [←H]
    field_simp [gp.ne',z.ne',w.ne',Real.pi_ne_zero];ring
theorem below_isotropic {L a G:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell L m φ a)(b:Boundary m φ)(gp:0<G)(an:a≠0):
    0<eta m .parallel G/entropy m G ∧ eta m .parallel G/entropy m G<1/(4*Real.pi):=by
  rw [(actual_aniso_viscosities h b gp).2]
  exact ⟨by positivity,div_lt_div_of_pos_right (exp_lt_one_iff.mpr (dil_negative h b an le_rfl)) (by positivity)⟩
#print axioms actual_polarizations
#print axioms actual_profile_flux
#print axioms actual_infalling_rate
#print axioms actual_aniso_viscosities
#print axioms below_isotropic
end AdS5CFT4.Gauge.AxionPlasma
