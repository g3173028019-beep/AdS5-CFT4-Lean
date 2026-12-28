import AdS5CFT4.Moduli.D3ProbeOrbitTurning
/-! Physical angular readout from the canonical angular momentum
and the true DBI radial first integral. Positive angular momentum is
chosen merely by orienting the transverse plane. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real Filter Set
open scoped Topology

def impact(e j:ℝ):ℝ:=j/sqrt (radialA e)
def criticalFourth(L e:ℝ):ℝ:=4*e*L^4/(e+2)
def impactRatio(L e j:ℝ):ℝ:=radialC L e/(radialA e*(impact e j)^4)

theorem discriminant_in_impact {L e j:ℝ}(ep:0<e):
    discriminant L e j=(radialA e)^2*((impact e j)^4-criticalFourth L e):=by
  have A:=radialA_pos ep
  have hs:=sq_sqrt A.le
  have h4:sqrt (radialA e)^4=(radialA e)^2:=by
    rw [show sqrt (radialA e)^4=(sqrt (radialA e)^2)^2 by ring,hs]
  unfold discriminant impact criticalFourth
  rw [div_pow,h4]
  unfold radialA radialC
  field_simp [ep.ne',show e+2≠0 by positivity]

theorem actual_impact_threshold {L e j:ℝ}(ep:0<e):
    (0<discriminant L e j ↔ criticalFourth L e<(impact e j)^4) ∧
    (discriminant L e j=0 ↔ (impact e j)^4=criticalFourth L e) :=by
  rw [discriminant_in_impact ep]
  have A:=radialA_pos ep
  constructor
  · rw [mul_pos_iff_of_pos_left (sq_pos_of_pos A),sub_pos]
  · rw [mul_eq_zero,sub_eq_zero];simp [A.ne']

theorem radial_angle_readout {L r u w:ℝ}(rp:0<r)(up:0<u)(phys:0<branch L r u w):
    w/u=angularP L r u w/(r^2*sqrt (radialNumerator L (energy L r u w) (angularP L r u w) r)):=by
  have gp:0<gamma L r u w:=inv_pos.mpr (sqrt_pos.mpr phys)
  have H: sqrt (radialNumerator L (energy L r u w) (angularP L r u w) r)=gamma L r u w*u:=by
    rw [←physical_first_integral rp phys,←mul_pow,sqrt_sq (mul_pos gp up).le]
  rw [H,angularP]
  field_simp [rp.ne',up.ne',gp.ne']

def inverseRadiusPoly(k s:ℝ):ℝ:=1-s^2+k*s^4

theorem actual_inverse_radius {L e j r:ℝ}(ep:0<e)(jp:0<j)(rp:0<r):
    radialNumerator L e j r=radialA e*inverseRadiusPoly (impactRatio L e j) (impact e j/r):=by
  have A:=radialA_pos ep
  have bp:0 < impact e j:=div_pos jp (sqrt_pos.mpr A)
  have hb:(impact e j)^2=j^2/radialA e:=by rw [impact,div_pow,sq_sqrt A.le]
  unfold radialNumerator inverseRadiusPoly impactRatio
  rw [div_pow (impact e j) r 2,div_pow (impact e j) r 4,hb]
  field_simp [A.ne',bp.ne',rp.ne']

theorem actual_angular_jacobian {L e j r:ℝ}(ep:0<e)(jp:0<j)(rp:0<r)
    (h:0 < inverseRadiusPoly (impactRatio L e j) (impact e j/r)):
    j/(r^2*sqrt (radialNumerator L e j r))=
      -(deriv (fun x=>impact e j/x) r)*(sqrt (inverseRadiusPoly (impactRatio L e j) (impact e j/r)))⁻¹:=by
  have A:=radialA_pos ep
  have J:deriv (fun x=>impact e j/x) r=(0*r-impact e j*1)/r^2:=((hasDerivAt_const r (impact e j)).div (hasDerivAt_id r) rp.ne').deriv
  rw [actual_inverse_radius ep jp rp,sqrt_mul A.le,J]
  unfold impact
  field_simp [rp.ne',(sqrt_pos.mpr A).ne',(sqrt_pos.mpr h).ne'] <;>ring

/-- Asymptotic velocity and relativistic mechanical energy relation:
the flat end of H=1+L⁴/r⁴ has actual γ∞=1+e.
The fourth-power threshold exhibits b_c ~ L sqrt(v) in the
nonrelativistic limit. -/
theorem nonrelativistic_threshold_identity {L v:ℝ}(hp:0<v)(h1:v<1):
    criticalFourth L ((sqrt (1-v^2))⁻¹-1)=4*L^4*v^2/(1+sqrt (1-v^2))^2:=by
  have hv:0<1-v^2:=by nlinarith
  let s:=sqrt (1-v^2)
  have sp:0<s:=sqrt_pos.mpr hv
  have hs:s^2=1-v^2:=sq_sqrt hv.le
  have hp1:0<1+s:=by positivity
  change criticalFourth L (s⁻¹-1)=4*L^4*v^2/(1+s)^2
  unfold criticalFourth
  have hd:s⁻¹-1+2=(1+s)/s:=by field_simp [sp.ne'];ring
  rw [hd]
  field_simp [sp.ne',hp1.ne'];linear_combination -L^4*hs

theorem threshold_ratio_limit {L:ℝ}(Lp:0<L):
    Tendsto (fun v=>criticalFourth L ((sqrt (1-v^2))⁻¹-1)/(L^4*v^2))
      (𝓝[>] (0:ℝ)) (𝓝 1):=by
  let f:ℝ→ℝ:=fun v=>4/(1+sqrt (1-v^2))^2
  have c:Continuous f:=by
    change Continuous (fun v:ℝ=>4/(1+sqrt (1-v^2))^2)
    have cD:Continuous (fun v:ℝ=>(1+sqrt (1-v^2))^2):=by fun_prop
    exact (continuous_const (y:=(4:ℝ))).div cD (fun x=>ne_of_gt (sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _))))
  have h: Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have H: f 0=1:=by norm_num [f]
    simpa [H] using (c.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with v hv
  rw [nonrelativistic_threshold_identity hv.1 hv.2]
  unfold f
  field_simp [Lp.ne',hv.1.ne',show 1+sqrt (1-v^2)≠0 by positivity] <;>ring

#print axioms actual_impact_threshold
#print axioms radial_angle_readout
#print axioms actual_angular_jacobian
#print axioms threshold_ratio_limit
end AdS5CFT4.Moduli.ProbeOrbit
