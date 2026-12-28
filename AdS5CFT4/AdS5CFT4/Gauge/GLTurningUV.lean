import AdS5CFT4.Gauge.GLTurningProfiles
/-! Actual AdS boundary falloff; the radial component is O(z⁶)
and the time and sphere components are O(z⁴). Genuine compact
UV expressions, not an asymptotic indicial guess. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTurningTT
open Real Filter Set
open scoped Topology

def cuvT(H z:ℝ):ℝ:= -3*H^2*(1+H^2*z^2)/(2*(1+3*H^2*z^2))
def cuvQ(H z:ℝ):ℝ:= -3*H^4*z^2/(1+3*H^2*z^2)
def cuvA(H z:ℝ):ℝ:=H^2/2

theorem actual_UV_profiles(H:ℝ){z:ℝ}(zp:0<z):
    T H (1/z)=z^4*cuvT H z∧Q H (1/z)=z^4*cuvQ H z∧
      A H (1/z)=z^4*cuvA H z:=by
  have Z:0<1/z:=by positivity
  have A0:0<1+3*H^2*z^2:=by positivity
  have D0:=denom_pos H Z
  rw [T_closed H Z]
  unfold Q A denom cuvT cuvQ cuvA
  constructor
  · field_simp [zp.ne',A0.ne',show (1/z)^2+3*H^2≠0 by positivity] <;>ring
  constructor
  · field_simp [zp.ne',A0.ne',show (1/z)^6+3*H^2*(1/z)^4≠0 from D0.ne'] <;>ring
  · field_simp [zp.ne'] <;>ring

theorem UV_norm_coefficients(H:ℝ):
    Tendsto (fun z=>T H (1/z)/z^4) (𝓝[>] 0) (𝓝 (-3*H^2/2))∧
    Tendsto (fun z=>Q H (1/z)/z^4) (𝓝[>] 0) (𝓝 0)∧
    Tendsto (fun z=>A H (1/z)/z^4) (𝓝[>] 0) (𝓝 (H^2/2)):=by
  have CT:Continuous (cuvT H):=by
    have A:Continuous (fun z:ℝ=> -3*H^2*(1+H^2*z^2)):=by fun_prop
    have B:Continuous (fun z:ℝ=>2*(1+3*H^2*z^2)):=by fun_prop
    exact A.div B (fun z=>by positivity)
  have CQ:Continuous (cuvQ H):=by
    have A:Continuous (fun z:ℝ=> -3*H^4*z^2):=by fun_prop
    have B:Continuous (fun z:ℝ=>1+3*H^2*z^2):=by fun_prop
    exact A.div B (fun z=>by positivity)
  have CA:Continuous (cuvA H):=continuous_const
  have U:=CT.continuousAt (x:=0)|>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have V:=CQ.continuousAt (x:=0)|>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have W:=CA.continuousAt (x:=0)|>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  norm_num [cuvT] at U
  norm_num [cuvQ] at V
  norm_num [cuvA] at W
  constructor
  · rw [show -3*H^2/2= -(3*H^2)/2 by ring]
    apply U.congr'
    filter_upwards [self_mem_nhdsWithin] with z (zp:0<z)
    rw [(actual_UV_profiles H zp).1]
    field_simp [zp.ne']
  constructor
  · apply V.congr'
    filter_upwards [self_mem_nhdsWithin] with z (zp:0<z)
    rw [(actual_UV_profiles H zp).2.1]
    field_simp [zp.ne']
  · apply W.congr'
    filter_upwards [self_mem_nhdsWithin] with z (zp:0<z)
    rw [(actual_UV_profiles H zp).2.2]
    field_simp [zp.ne']

#print axioms actual_UV_profiles
#print axioms UV_norm_coefficients
end AdS5CFT4.Gauge.GLTurningTT
