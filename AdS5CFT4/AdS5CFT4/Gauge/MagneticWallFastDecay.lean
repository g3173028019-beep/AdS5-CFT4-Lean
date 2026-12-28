import AdS5CFT4.Gauge.MagneticWallResonance
/-! # A sharp enough UV estimate to expose the logarithm
The previous e^(-ρ) bound normalized the metric, but cannot control the
quadratic remainder divided by m=O(e^(-4ρ)). The neutral force tends to
4(1-v); use that improvement to obtain a genuine e^(-3ρ) bound. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set Filter
open scoped Topology
theorem fast:∃a C:ℝ,0≤a ∧ 0<C ∧ ∀t≥a,1-V0 t+M0 t≤C*exp (-3*t):=by
  have cv:=vUV data.1 (show base.1<12 by rw [data.2.1];norm_num)
  change Tendsto V0 atTop (𝓝 1) at cv
  have sg:ContinuousAt gain 1:=by
    unfold gain den S rad;fun_prop (disch:=norm_num)
  have g1:gain 1=4:=by norm_num [gain,den,S,rad]
  have near:=sg.tendsto.comp cv;rw [g1] at near
  obtain ⟨A,Aok⟩:=eventually_atTop.1
    ((cv.eventually (Ioi_mem_nhds (by norm_num:(7/8:ℝ)<1))).and (near.eventually (Ioi_mem_nhds (by norm_num:(7/2:ℝ)<4))))
  let a:=max A 0
  let F:=fun t=>1-V0 t+M0 t
  have pos:0<F a:=by dsimp [F];linarith [magnetic_positive a,show V0 a≤1 from (data.2.2 a).1.2.2]
  refine ⟨a,F a*exp (3*a),le_max_right ..,mul_pos pos (exp_pos _),?_⟩
  intro t ht
  have d (s:ℝ):HasDerivAt F (-vEq (A0 s) (V0 s) (M0 s)+ -4*M0 s*V0 s) s:=((everywhere s).2.const_sub 1).fun_add (everywhere s).1
  have e:=compare (y:=F) (c:=0) (k:=-3) ht (fun s _=>d s) (by
    intro s hs;have p:=Aok s ((le_max_left ..).trans hs.1);have D:=data.2.2 s
    have mag:=magnetic_force (m:=M0 s) (v:=V0 s) D.1.1.1 D.1.2.1 D.1.1.2 D.1.2.2
    change vEq (A0 s) (V0 s) (M0 s)=_ at mag
    have Kmin:-(1/3:ℝ)≤K (M0 s) (V0 s):=by
      unfold K;have e:0≤V0 s/(2*(S 0 (V0 s)+S (M0 s) (V0 s))):=div_nonneg D.1.1.2 (by unfold S;positivity)
      linarith
    change 7/8<V0 s ∧ 7/2<gain (V0 s) at p
    rw [mag];dsimp [F];nlinarith [show V0 s≤1 from D.1.2.2,(magnetic_positive s).le,mul_nonneg (magnetic_positive s).le (sub_nonneg.mpr Kmin),
      mul_nonneg (sub_nonneg.mpr (show V0 s≤1 from D.1.2.2)) (sub_nonneg.mpr p.2.le),
      mul_nonneg (magnetic_positive s).le (sub_nonneg.mpr p.1.le)])
  have ex:exp (-3*(t-a))=exp (3*a)*exp (-3*t):=by rw [←exp_add];congr 1;ring
  change F t≤_;rw [ex,sub_zero,sub_zero] at e;linarith [e]
theorem square_small {a C:ℝ} (ha:0≤a) (c:0<C) (h:∀t≥a,1-V0 t+M0 t≤C*exp (-3*t)) {t:ℝ} (ht:a≤t):
    (1-V0 t)^2/M0 t≤(C^2/6)*exp (-2*t):=by
  have h0:M0 0=6:=by change (flow.atTime base 0).1=_;rw [flow.start _ (box_region data.1),data.2.1]
  have lo:=positive_mass data.1 (a:=0) le_rfl (ha.trans ht);change exp _*M0 0≤M0 t at lo;rw [sub_zero,h0] at lo
  have sw:0≤1-V0 t:=sub_nonneg.mpr (show V0 t≤1 from (data.2.2 t).1.2.2)
  apply (div_le_iff₀ (magnetic_positive t)).2
  calc
    _ ≤ (C*exp (-3*t))^2:=pow_le_pow_left₀ sw (by linarith [h t ht,magnetic_positive t]) 2
    _ = C^2/6*exp (-2*t)*(exp (-4*t)*6):=by
      rw [mul_pow,show exp (-3*t)^2=exp (-2*t)*exp (-4*t) by rw [pow_two,←exp_add,←exp_add];congr 1;ring];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)
#print axioms fast
#print axioms square_small
end AdS5CFT4.Gauge.MagneticWall.Flow
