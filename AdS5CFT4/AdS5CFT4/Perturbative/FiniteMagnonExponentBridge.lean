import AdS5CFT4.Perturbative.FiniteMagnonLogBridge

/-! Full leading classical exponential for the selected travelling
segment, conditional only on exactly the previously proved K log
endpoint. The finite momentum, not merely the infinite-momentum
limit, is used in the exponential normalization. No arbitrary fixed
p uniform-in-v statement or quantum Lüscher derivation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnonEdge
open Real Set Filter MeasureTheory
open scoped Topology

theorem sqrt_zero:Tendsto (fun a:ℝ=>sqrt a) rightZero (𝓝 0):=by
  simpa using continuous_sqrt.continuousAt (x:=0).tendsto.mono_left
    (show rightZero ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)

theorem measuredP_limit{v:ℝ}(V:0<v)(U:v<1):
    Tendsto (measuredP v) rightZero (𝓝 (Pzero v)):=by
  have T:=((angle_scale V U).mul sqrt_zero).add_const (Pzero v)
  simp only [zero_mul,zero_add] at T
  refine T.congr' ?_
  filter_upwards [right_small] with a A
  change (measuredP v a-Pzero v)/sqrt a*sqrt a+Pzero v=measuredP v a
  rw [div_mul_cancel₀ _ (sqrt_ne_zero'.mpr A.1)]
  ring

theorem measured_sine_limit{v:ℝ}(V:0<v)(U:v<1):
    Tendsto (fun a=>sin (measuredP v a)) rightZero (𝓝 (sqrt (c v))):=by
  have T:=continuous_sin.continuousAt.tendsto.comp (measuredP_limit V U)
  simpa only [Function.comp_def,(Pzero_trig V U).1] using T

theorem measuredE_limit{v:ℝ}(V:0<v)(U:v<1):
    Tendsto (measuredE v) rightZero (𝓝 (sqrt (c v))):=by
  have H:Tendsto (fun a:ℝ=>a) rightZero (𝓝 0):=nhdsWithin_le_nhds
  have E:=((physical_relative_first_order V U).mul H).add (measured_sine_limit V U)
  simp only [mul_zero,zero_add] at E
  refine E.congr' ?_
  filter_upwards [right_small] with a A
  change (measuredE v a-sin (measuredP v a))/a*a+sin (measuredP v a)=measuredE v a
  rw [div_mul_cancel₀ _ A.1.ne']
  ring

theorem spin_log{v:ℝ}(V:0<v)(U:v<1)
    (Klog:Tendsto (fun e=>K e+log e/2) rightZero (𝓝 (log 4))):
    Tendsto (fun a=>spinJ v a/sqrt (c v)+log a/2) rightZero
      (𝓝 (log 4+log (c v)/2-1)):=by
  obtain ⟨C,D⟩:=c_data V U
  have T:=(total_energy_log V U Klog).sub ((measuredE_limit V U).div_const (sqrt (c v)))
  rw [div_self (sqrt_ne_zero'.mpr C)] at T
  exact T.congr (fun a=>by unfold spinJ;ring)

theorem log_exp_mass{v:ℝ}(V:0<v)(U:v<1)
    (Klog:Tendsto (fun e=>K e+log e/2) rightZero (𝓝 (log 4))):
    Tendsto (fun a=>a*exp (2*spinJ v a/sqrt (c v))) rightZero
      (𝓝 (16*c v*exp (-2))) :=by
  obtain ⟨C,D⟩:=c_data V U
  have T:=((spin_log V U Klog).const_mul 2).exp
  rw [←Real.exp_eq_exp_ℝ] at T
  have E:2*(log 4+log (c v)/2-1)=2*log 4+log (c v)-2:=by ring
  rw [E,sub_eq_add_neg,exp_add,exp_add,show (2:ℝ)*log 4=log (4^2) by rw [log_pow];norm_num,
    exp_log (by norm_num),exp_log C] at T
  norm_num at T
  refine T.congr' ?_
  filter_upwards [right_small] with a A
  change exp (2*(spinJ v a/sqrt (c v)+log a/2))=a*exp (2*spinJ v a/sqrt (c v))
  rw [show 2*(spinJ v a/sqrt (c v)+log a/2)=2*spinJ v a/sqrt (c v)+log a by ring,
    exp_add,exp_log A.1,mul_comm]

theorem physical_exponential_at_limit_angle{v:ℝ}(V:0<v)(U:v<1)
    (Klog:Tendsto (fun e=>K e+log e/2) rightZero (𝓝 (log 4))):
    Tendsto (fun a=>(measuredE v a-sin (measuredP v a))*exp (2*spinJ v a/sqrt (c v)))
      rightZero (𝓝 (-4*(c v)*sqrt (c v)*exp (-2))):=by
  have H:=(physical_relative_first_order V U).mul (log_exp_mass V U Klog)
  have F:(-sqrt (c v)/4)*(16*c v*exp (-2))= -4*c v*sqrt (c v)*exp (-2):=by ring
  rw [F] at H
  refine H.congr' ?_
  filter_upwards [right_small] with a A
  change (measuredE v a-sin (measuredP v a))/a*(a*exp (2*spinJ v a/sqrt (c v)))=_
  rw [←mul_assoc,div_mul_cancel₀ _ A.1.ne']

theorem scaled_spin_zero{v:ℝ}(V:0<v)(U:v<1)
    (Klog:Tendsto (fun e=>K e+log e/2) rightZero (𝓝 (log 4))):
    Tendsto (fun a=>spinJ v a*sqrt a) rightZero (𝓝 0):=by
  have C:0<c v:=(c_data V U).1
  have L:Tendsto (fun a:ℝ=>log a*sqrt a) rightZero (𝓝 0):=by
    simpa [sqrt_eq_rpow] using tendsto_log_mul_rpow_nhdsGT_zero (show 0<(1:ℝ)/2 by norm_num)
  have T:=((spin_log V U Klog).mul sqrt_zero).sub (L.div_const 2)
  simp only [mul_zero,zero_div,sub_zero] at T
  have H:=T.mul_const (sqrt (c v))
  simp only [zero_mul] at H
  refine H.congr (fun a=>?_ )
  change ((spinJ v a/sqrt (c v)+log a/2)*sqrt a-log a*sqrt a/2)*sqrt (c v)=_
  field_simp [sqrt_ne_zero'.mpr C] <;>ring

theorem sine_scale{v:ℝ}(V:0<v)(U:v<1):
    Tendsto (fun a=>(sin (measuredP v a)-sqrt (c v))/sqrt a) rightZero (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (angle_scale V U).norm) (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
  filter_upwards [right_small] with a A
  rw [←(Pzero_trig V U).1]
  simp only [norm_eq_abs,abs_div,abs_of_pos (sqrt_pos.mpr A.1)]
  exact div_le_div_of_nonneg_right (abs_sin_sub_sin_le _ _) (sqrt_nonneg a)

theorem actual_exponent_difference{v:ℝ}(V:0<v)(U:v<1)
    (Klog:Tendsto (fun e=>K e+log e/2) rightZero (𝓝 (log 4))):
    Tendsto (fun a=>2*spinJ v a/sin (measuredP v a)-2*spinJ v a/sqrt (c v))
      rightZero (𝓝 0):=by
  have C:0<c v:=(c_data V U).1
  have D:=sqrt_pos.mpr C
  have S:=measured_sine_limit V U
  have E:=((scaled_spin_zero V U Klog).mul (sine_scale V U)).const_mul (-2:ℝ)
  have H:=E.div (S.mul_const (sqrt (c v))) (by positivity)
  simp only [zero_mul,mul_zero,zero_div] at H
  refine H.congr' ?_
  filter_upwards [right_small,S.eventually_ne D.ne'] with a A M
  change -2*(spinJ v a*sqrt a*((sin (measuredP v a)-sqrt (c v))/sqrt a))/
    (sin (measuredP v a)*sqrt (c v))=_
  field_simp [sqrt_ne_zero'.mpr A.1,M,D.ne'] <;>ring

theorem physical_finite_angle_exponential{v:ℝ}(V:0<v)(U:v<1)
    (Klog:Tendsto (fun e=>K e+log e/2) rightZero (𝓝 (log 4))):
    Tendsto (fun a=>(measuredE v a-sin (measuredP v a))*exp (2*spinJ v a/sin (measuredP v a)))
      rightZero (𝓝 (-4*c v*sqrt (c v)*exp (-2))):=by
  have E:=(physical_exponential_at_limit_angle V U Klog).mul ((actual_exponent_difference V U Klog).exp)
  rw [←Real.exp_eq_exp_ℝ] at E
  simp only [exp_zero,mul_one] at E
  refine E.congr (fun a=>?_ )
  change (measuredE v a-sin (measuredP v a))*exp (2*spinJ v a/sqrt (c v))*
    exp (2*spinJ v a/sin (measuredP v a)-2*spinJ v a/sqrt (c v))=_
  rw [mul_assoc,←exp_add]
  congr 1
  ring

#print axioms spin_log
#print axioms physical_finite_angle_exponential
end AdS5CFT4.Perturbative.FiniteMagnonEdge
