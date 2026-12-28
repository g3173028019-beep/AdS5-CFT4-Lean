import AdS5CFT4.Moduli.D3ProbeOrbitAngle
/-! Exact rationalized small-impact-ratio expansion of the genuine
turning-angle integral. A clipped continuous extension makes the
regular compact integrand safe in an entire parameter neighborhood;
no exchange of limits at the original turning singularity. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeOrbit
open Real MeasureTheory Set Filter
open scoped Interval Topology

def clip(d:ℝ):ℝ:=min (max d 0) (1/2)
def angleDiffKernel(d θ:ℝ):ℝ:=
    sin θ^2/(angleDen (clip d) θ*(1+angleDen (clip d) θ))
def angleDiffIntegral(d:ℝ):ℝ:=∫θ in (0:ℝ)..(Real.pi/2),angleDiffKernel d θ

theorem clip_nonneg(d:ℝ):0≤clip d:=by unfold clip;positivity
theorem clip_bound(d:ℝ):clip d<1:=lt_of_le_of_lt (min_le_right _ _) (by norm_num)
theorem clip_eq {d:ℝ}(dp:0≤d)(db:d≤1/2):clip d=d:=by unfold clip;rw [max_eq_left dp,min_eq_left db]

theorem angleDiff_cont:Continuous angleDiffIntegral:=by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have C:Continuous (fun p:ℝ×ℝ=>angleDen (clip p.1) p.2):=by unfold angleDen clip;fun_prop
  apply (by fun_prop : Continuous (fun p:ℝ×ℝ=>sin p.2^2)).div (C.mul (continuous_const.add C))
  intro p
  have h:=angle_den_pos (clip_nonneg p.1) (clip_bound p.1) p.2
  exact mul_ne_zero h.ne' (add_pos zero_lt_one h).ne'

theorem zero_angleDiff:angleDiffIntegral 0=Real.pi/8:=by
  unfold angleDiffIntegral
  have E:angleDiffKernel 0=(fun θ=>sin θ^2/2):=by
    funext θ
    norm_num [angleDiffKernel,clip,angleDen]
  rw [E,intervalIntegral.integral_div,integral_sin_sq]
  simp;ring

theorem angle_departure_integral {d:ℝ}(dp:0≤d)(db:d≤1/2):
    (∫θ in (0:ℝ)..(Real.pi/2),angleKernel d θ)-Real.pi/2=d*angleDiffIntegral d:=by
  have h1:d<1:=by linarith
  have c:Continuous (angleKernel d):=by
    apply Continuous.inv₀
    · fun_prop
    · intro θ;exact (angle_den_pos dp h1 θ).ne'
  have E:∀θ:ℝ,angleKernel d θ-1=d*angleDiffKernel d θ:=by
    intro θ
    rw [angleDiffKernel,clip_eq dp db,angleKernel]
    have h:=angle_den_pos dp h1 θ
    have hs:=sq_sqrt (sqrt_pos.mp h).le
    have hS:angleDen d θ^2=1-d*sin θ^2:=hs
    field_simp [h.ne',(add_pos zero_lt_one h).ne']
    nlinarith
  rw [angleDiffIntegral,←intervalIntegral.integral_const_mul]
  have H:=intervalIntegral.integral_sub (μ:=volume) (a:=(0:ℝ)) (b:=Real.pi/2)
    (c.intervalIntegrable 0 _) (intervalIntegrable_const (c:=(1:ℝ)))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at H
  rw [←H]
  exact intervalIntegral.integral_congr (fun θ _=>E θ)

theorem normalized_deflection_exact {d:ℝ}(dp:0<d)(db:d≤1/2):
    deflection d/d=Real.pi/(1+sqrt (1+d))+2*sqrt (1+d)*angleDiffIntegral d:=by
  have h:0<1+d:=by positivity
  have hp:0<1+sqrt (1+d):=by positivity
  have hs:=sq_sqrt h.le
  have he:=angle_departure_integral dp.le db
  unfold deflection halfAngle
  rw [show (∫θ in (0:ℝ)..(Real.pi/2),angleKernel d θ)=Real.pi/2+d*angleDiffIntegral d by linarith]
  field_simp [dp.ne',hp.ne']
  linear_combination Real.pi*hs

theorem leading_deflection_d:
    Tendsto (fun d=>deflection d/d) (𝓝[>] (0:ℝ)) (𝓝 (3*Real.pi/4)):=by
  let f:ℝ→ℝ:=fun d=>Real.pi/(1+sqrt (1+d))+2*sqrt (1+d)*angleDiffIntegral d
  have C:Continuous f:=by
    unfold f
    have cD:Continuous (fun d:ℝ=>1+sqrt (1+d)):=by fun_prop
    exact ((continuous_const (y:=Real.pi)).div cD fun x=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _))).add
      ((by fun_prop : Continuous (fun d:ℝ=>2*sqrt (1+d))).mul angleDiff_cont)
  have h: f 0=3*Real.pi/4:=by unfold f;rw [zero_angleDiff];norm_num;ring
  have H:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (3*Real.pi/4)):=by
    simpa [h] using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with d hd
  exact (normalized_deflection_exact hd.1 hd.2.le).symm

/-- The parameter d is removed using the independently verified
physical inverse-radius polynomial k=d/(1+d)^2. Hence the leading
large impact angle, at fixed energy, is 3π/4 times k. -/
theorem leading_deflection_k:
    Tendsto (fun d=>deflection d/orbitKappa d) (𝓝[>] (0:ℝ)) (𝓝 (3*Real.pi/4)):=by
  have h:Tendsto (fun d:ℝ=>(1+d)^2) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have c:Continuous (fun d:ℝ=>(1+d)^2):=by fun_prop
    simpa using (c.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have H:=leading_deflection_d.mul h
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with d (hd:0<d)
  unfold orbitKappa
  field_simp [hd.ne',show 1+d≠0 by positivity]
#print axioms angle_departure_integral
#print axioms leading_deflection_k
end AdS5CFT4.Moduli.ProbeOrbit
