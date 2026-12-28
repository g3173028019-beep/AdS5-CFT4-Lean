import AdS5CFT4.Moduli.D3ProbeOrbitDeflection
/-! Realization of the regular turning-angle parameter for every
positive noncritical scattering impact. Its small parameter comes
from the actual canonical momentum and energy, not from choosing
a generic elliptic integral independently of the orbit. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real Filter Set MeasureTheory
open scoped Topology Interval

def orbitDelta(k:ℝ):ℝ:=(1-sqrt (1-4*k))/(1+sqrt (1-4*k))

theorem actual_delta {k:ℝ}(kp:0<k)(k1:k<1/4):
    0<orbitDelta k ∧ orbitDelta k<1 ∧ orbitKappa (orbitDelta k)=k:=by
  have p:0<1-4*k:=by linarith
  let s:=sqrt (1-4*k)
  have sp:0<s:=sqrt_pos.mpr p
  have s1:s<1:=by rw [←sqrt_one];exact sqrt_lt_sqrt p.le (by linarith)
  have hp:0<1+s:=by positivity
  have hs:s^2=1-4*k:=sq_sqrt p.le
  change 0<(1-s)/(1+s) ∧ (1-s)/(1+s)<1 ∧ orbitKappa ((1-s)/(1+s))=k
  refine ⟨div_pos (sub_pos.mpr s1) hp,(div_lt_iff₀ hp).mpr (by linarith),?_⟩
  unfold orbitKappa
  have h:1+(1-s)/(1+s)=2/(1+s):=by field_simp [hp.ne'];ring
  rw [h]
  field_simp [hp.ne'];linear_combination -hs

theorem kappa_physical {L e j:ℝ}(Lp:0<L)(ep:0<e)(jp:0<j)(hd:0<discriminant L e j):
    0 < impactRatio L e j ∧ impactRatio L e j<1/4:=by
  have A:=radialA_pos ep
  have C:=radialC_pos ep Lp
  have bp:0 < impact e j:=div_pos jp (sqrt_pos.mpr A)
  have hp:0<radialA e*(impact e j)^4:=by positivity
  have b4:(impact e j)^4=j^4/(radialA e)^2:=by
    unfold impact
    rw [div_pow,show sqrt (radialA e)^4=(sqrt (radialA e)^2)^2 by ring,sq_sqrt A.le]
  constructor
  · exact div_pos C hp
  · unfold impactRatio
    apply (div_lt_iff₀ hp).mpr
    rw [b4]
    unfold discriminant at hd
    have he:(1/4)*(radialA e*(j^4/(radialA e)^2))=j^4/(4*radialA e):=by field_simp [A.ne'] <;>ring
    rw [he]
    exact (lt_div_iff₀ (mul_pos (by norm_num) A)).mpr (by nlinarith)

theorem delta_limit:
    Tendsto orbitDelta (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have C:Continuous orbitDelta:=by
    unfold orbitDelta
    have C1:Continuous (fun x:ℝ=>1-sqrt (1-4*x)):=by fun_prop
    have C2:Continuous (fun x:ℝ=>1+sqrt (1-4*x)):=by fun_prop
    exact C1.div C2 (fun x=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)))
  simpa [orbitDelta] using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem delta_right_limit:
    Tendsto orbitDelta (𝓝[>] (0:ℝ)) (𝓝[>] 0):=by
  rw [nhdsWithin]
  apply Filter.tendsto_inf.2
  refine ⟨delta_limit,?_⟩
  rw [tendsto_principal]
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num)] with k h
  exact (actual_delta h.1 h.2).1

theorem deflection_normalized_physical:
    Tendsto (fun k=>deflection (orbitDelta k)/k) (𝓝[>] (0:ℝ)) (𝓝 (3*Real.pi/4)):=by
  apply (leading_deflection_k.comp delta_right_limit).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num)] with k hk
  simp only [Function.comp_apply,(actual_delta hk.1 hk.2).2.2]

/-- Original angular integral on any compact exterior segment of the
outward scattering branch, exactly transformed to inverse radius.
The condition excludes the turning point (handled by the actual
one-sided sine substitution separately). -/
theorem actual_radial_angle_change {L e j a b:ℝ}(ep:0<e)(jp:0<j)(ap:0<a)(ab:a≤b)
    (P:∀r∈Icc a b,0 < inverseRadiusPoly (impactRatio L e j) (impact e j/r)):
    (∫r in a..b,j/(r^2*sqrt (radialNumerator L e j r)))=
      ∫u in impact e j/b..impact e j/a,(sqrt (inverseRadiusPoly (impactRatio L e j) u))⁻¹:=by
  let U:ℝ→ℝ:=fun r=>impact e j/r
  have d:∀r∈uIcc a b,HasDerivAt U (-impact e j/r^2) r:=by
    rw [uIcc_of_le ab];intro r hr
    have rp:0<r:=ap.trans_le hr.1
    change HasDerivAt ((fun _=>impact e j)/id) (-impact e j/r^2) r
    simpa only [zero_mul,mul_one,zero_sub,id_eq] using ((hasDerivAt_const r (impact e j)).div (hasDerivAt_id r) rp.ne')
  have cD:ContinuousOn (fun r=> -impact e j/r^2) (uIcc a b):=by
    intro r hr
    rw [uIcc_of_le ab] at hr
    have rp:0<r:=ap.trans_le hr.1
    exact ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ rp.ne'))).continuousWithinAt
  have H:ContinuousOn (fun u=>(sqrt (inverseRadiusPoly (impactRatio L e j) u))⁻¹) (U '' uIcc a b):=by
    intro u hu
    obtain ⟨r,hr,rfl⟩:=hu
    rw [uIcc_of_le ab] at hr
    have c:Continuous (fun u=>sqrt (inverseRadiusPoly (impactRatio L e j) u)):=by unfold inverseRadiusPoly;fun_prop
    exact (c.continuousAt.inv₀ (sqrt_pos.mpr (P r hr)).ne').continuousWithinAt
  have D:=intervalIntegral.integral_comp_mul_deriv' d cD H
  change _=∫u in U b..U a,_
  rw [intervalIntegral.integral_symm (a:=U a) (b:=U b),←D,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ab] at hr
  have rp:=ap.trans_le hr.1
  simp only [Function.comp_apply]
  rw [actual_angular_jacobian ep jp rp (P r hr)]
  have E:deriv (fun r=>impact e j/r) r= -impact e j/r^2:=(d r (by simpa [uIcc_of_le ab] using hr)).deriv
  rw [E]
  unfold U
  ring
#print axioms actual_delta
#print axioms deflection_normalized_physical
#print axioms actual_radial_angle_change
end AdS5CFT4.Moduli.ProbeOrbit
