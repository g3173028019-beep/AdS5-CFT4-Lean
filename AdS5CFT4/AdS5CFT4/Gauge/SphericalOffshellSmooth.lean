import AdS5CFT4.Gauge.SphericalOffshellBolt
/-! Joint smoothness of the fixed-period off-shell family in H and
Cartesian disk chart, with genuine fixed boundary metric source.
The deformation has no bolt cone or boundary-metric deformation;
its lapse adjustment vanishes as O(z^6) at the boundary. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOffshell
open Real Filter Set
open AdS5CFT4.Gauge.SphericalBolt
open scoped Topology
theorem joint_c0_smooth {L h K:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(x y:ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>c0 L p.1 K) (h,x,y):=by
  have C:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>kappa L p.1) (h,x,y):=by
    unfold kappa
    fun_prop (disch:=first|exact hp.ne'|exact pow_ne_zero _ lp.ne')
  exact contDiffAt_const.div C (kappa_pos lp hp).ne'
theorem joint_factor_smooth {L h K:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(x y:ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>factor (c0 L p.1 K) (sqRadius p)) (h,x,y):=by
  have C:=joint_c0_smooth lp hp kp x y
  have S:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>1+sqRadius p) (h,x,y):=by unfold sqRadius;fun_prop
  have N:(1+sqRadius (h,x,y))^3≠0:=by unfold sqRadius;positivity
  exact contDiffAt_const.add ((C.sub contDiffAt_const).div (S.pow 3) N)
theorem joint_ratio_smooth {L h K:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(x y:ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>ratio (c0 L p.1 K) (sqRadius p)) (h,x,y):=
  (joint_factor_smooth lp hp kp x y).div (joint_c0_smooth lp hp kp x y) (div_pos kp (kappa_pos lp hp)).ne'
theorem joint_slope_smooth {L h K:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(x y:ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>slope (c0 L p.1 K) (sqRadius p)) (h,x,y):=by
  have C:=joint_c0_smooth lp hp kp x y
  have S:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>1+sqRadius p) (h,x,y):=by unfold sqRadius;fun_prop
  have T:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>3+3*sqRadius p+(sqRadius p)^2) (h,x,y):=by unfold sqRadius;fun_prop
  have N:(1+sqRadius (h,x,y))^3≠0:=by unfold sqRadius;positivity
  exact ((contDiffAt_const.sub C).mul T).div (S.pow 3) N
theorem actual_joint_smooth {L h K:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(x y U V:ℝ):
    ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>newCart L p.1 K p.2.1 p.2.2 U V) (h,x,y):=by
  have B:=joint_B_smooth lp hp x y
  have C:=joint_C_smooth lp hp x y
  have P:=joint_ratio_smooth lp hp kp x y
  have Q:=joint_slope_smooth lp hp kp x y
  have F:=joint_c0_smooth lp hp kp x y
  have N: c0 L h K≠0:=(div_pos kp (kappa_pos lp hp)).ne'
  have J:ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ×ℝ=>(p.2.1*U+p.2.2*V)^2) (h,x,y):=by fun_prop
  exact (((B.mul (P.pow 2)).mul contDiffAt_const).add
    ((C.sub (B.mul ((Q.div F N).mul (P.add contDiffAt_const)))).mul J))
def compactFactor(c z:ℝ):ℝ:=1+(c-1)*z^6/(1+z^2)^3
theorem actual_compact_factor (c:ℝ){z:ℝ}(zp:0<z):factor c (1/z^2)=compactFactor c z:=by
  unfold factor compactFactor
  field_simp [zp.ne',show 1+z^2≠0 by positivity,show 1+1/z^2≠0 by positivity]
  ring
theorem actual_fixed_UV_time {L h K:ℝ}(lp:0<L)(hp:0<h)(kp:0<K):
    Tendsto (fun z:ℝ=>L^2*newB L h K (1/z^2)) (𝓝[>] 0) (𝓝 (1/K^2)):=by
  have P:ContinuousAt (UVtime L h) 0:=by
    have A:Continuous (UVn L h):=by unfold UVn;fun_prop
    have B:Continuous (UVd L h):=by unfold UVd;fun_prop
    exact A.continuousAt.div B.continuousAt (UVd_pos lp h 0).ne'
  have Q:ContinuousAt (compactFactor (c0 L h K)) 0:=by
    unfold compactFactor;fun_prop (disch:=norm_num)
  have T:Tendsto (UVtime L h) (𝓝[>] 0) (𝓝 (1/(kappa L h)^2)):=by
    rw [←UV_boundary_value lp hp]
    exact P.tendsto.mono_left nhdsWithin_le_nhds
  have F:Tendsto (compactFactor (c0 L h K)) (𝓝[>] 0) (𝓝 1):=by
    simpa [compactFactor] using Q.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have V:=T.mul ((F.div_const (c0 L h K)).pow 2)
  have E:1/(kappa L h)^2*(1/c0 L h K)^2=1/K^2:=by
    unfold c0;field_simp [kp.ne',(kappa_pos lp hp).ne']
  rw [E] at V
  apply V.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change 0<z at hz
  rw [←actual_compact_bolt_time lp hp hz,←actual_compact_factor _ hz]
  unfold newB ratio;ring
theorem actual_fixed_UV_sphere (L h:ℝ):
    Tendsto (fun z:ℝ=>L^2*(1+h^2*z^2)) (𝓝[>] 0) (𝓝 (L^2)):=by
  have P:ContinuousAt (fun z:ℝ=>L^2*(1+h^2*z^2)) 0:=by fun_prop
  simpa using P.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
#print axioms actual_joint_smooth
#print axioms actual_fixed_UV_time
#print axioms actual_fixed_UV_sphere
end AdS5CFT4.Gauge.SphericalOffshell
