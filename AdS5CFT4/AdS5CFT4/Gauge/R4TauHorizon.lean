import AdS5CFT4.Gauge.R4TauEquation
/-! Actual horizon-regular logarithmic Taylor slopes, and a
genuine radial profile realizing the selected truncated expansion.
The purely algebraic frequency variable z=iω is continued only
at the selected coefficient order; no finite-γ full solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Tau
open Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.R4Current (f interior_f actual_f_jet)
open AdS5CFT4.Gauge.R4Kappa (bD)
open scoped Topology Interval
def n2(u:ℝ):ℝ:= -1+u*(log (1+u)+1-log 2)
def n21(u:ℝ):ℝ:=u*flux21 u
theorem actual_n2 {u:ℝ}(up:0<u):u*flux2 u=n2 u:=by unfold flux2 n2;field_simp [up.ne'];ring
theorem actual_l2_value {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):l2 u=n2 u/f u:=by
  unfold l2 wt AdS5CFT4.Gauge.R4Kappa.weight
  rw [←actual_n2 hu.1];field_simp [hu.1.ne',(interior_f hu).ne'] <;>ring
theorem actual_l21_value {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):l21 u=n21 u/f u:=by
  unfold l21 n21 wt AdS5CFT4.Gauge.R4Kappa.weight;field_simp [hu.1.ne',(interior_f hu).ne'] <;>ring
theorem n2_jet_one: HasDerivAt n2 (3/2:ℝ) 1:=by
  have D:HasDerivAt (fun u:ℝ=>log (1+u)) (1/2:ℝ) 1:=by
    convert ((hasDerivAt_id' (1:ℝ)).const_add 1).log (by norm_num:(1:ℝ)+1≠0) using 1 <;>norm_num [add_comm]
  unfold n2
  apply ((((hasDerivAt_id' (1:ℝ)).fun_mul ((D.add_const 1).sub_const (log 2))).const_add (-1))).congr_deriv
  norm_num
theorem n21_jet_one:HasDerivAt n21 (-1557:ℝ) 1:=by
  apply ((hasDerivAt_id' (1:ℝ)).fun_mul (actual_flux21_jet (by norm_num:(-1:ℝ)<1))).congr_deriv
  rw [actual_horizon_fluxes.2.1]
  unfold flux21D PD QD Q
  norm_num
theorem quotient_horizon {N:ℝ→ℝ}{d:ℝ}(D:HasDerivAt N d 1)(N1:N 1=0):
    Tendsto (fun u=>N u/f u) (𝓝[<] (1:ℝ)) (𝓝 (d/(-2))) :=by
  have F1:f 1=0:=by norm_num [f]
  have J:HasDerivAt f (-2:ℝ) 1:=by simpa using actual_f_jet 1
  have A:=(hasDerivAt_iff_tendsto_slope_left_right.mp D).1
  have B:=(hasDerivAt_iff_tendsto_slope_left_right.mp J).1
  apply (A.div B (by norm_num:(-2:ℝ)≠0)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u<1 at hu
  have E:u-1≠0:=sub_ne_zero.mpr hu.ne
  unfold slope
  simp only [N1,F1,Pi.div_apply,vsub_eq_sub,sub_zero,smul_eq_mul]
  rw [mul_div_mul_left _ _ (inv_ne_zero E)]
def l2regular(u:ℝ):ℝ:=if u=1 then -3/4 else n2 u/f u
def l21regular(u:ℝ):ℝ:=if u=1 then 1557/2 else n21 u/f u
theorem actual_l2_limit:Tendsto l2regular (𝓝[<] (1:ℝ)) (𝓝 (-3/4:ℝ)):=by
  have J:=quotient_horizon n2_jet_one (by norm_num [n2])
  norm_num at J ⊢
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp [l2regular,ne_of_lt (show u<1 from hu)]
theorem actual_l21_limit:Tendsto l21regular (𝓝[<] (1:ℝ)) (𝓝 (1557/2:ℝ)):=by
  have J:=quotient_horizon n21_jet_one (by simp [n21,actual_horizon_fluxes.2.1])
  norm_num at J ⊢
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp [l21regular,ne_of_lt (show u<1 from hu)]
theorem l2_continuous:ContinuousOn l2regular (Icc (0:ℝ) 1):=by
  intro u hu
  by_cases H:u=1
  · subst u
    rw [continuousWithinAt_Icc_iff_Iic (by norm_num:(0:ℝ)<1),
      show Iic (1:ℝ)=insert 1 (Iio 1) by
        ext t
        simp only [mem_Iic,mem_insert_iff,mem_Iio]
        constructor
        · intro h;exact h.eq_or_lt
        · rintro (h|h) <;>linarith,
      continuousWithinAt_insert_self]
    simpa [ContinuousWithinAt,l2regular] using actual_l2_limit
  · have X:u<1:=lt_of_le_of_ne hu.2 H
    have P:0<f u:=by unfold f; nlinarith [mul_pos (sub_pos.mpr X) (show 0<1+u by linarith [hu.1])]
    have N:ContinuousAt n2 u:=by
      unfold n2;fun_prop (disch:=linarith [hu.1])
    have C:ContinuousAt (fun t=>n2 t/f t) u:=N.div (actual_f_jet u).continuousAt P.ne'
    apply ContinuousAt.continuousWithinAt
    apply C.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds X] with t ht
    simp [l2regular,ht.ne]
theorem l21_continuous:ContinuousOn l21regular (Icc (0:ℝ) 1):=by
  intro u hu
  by_cases H:u=1
  · subst u
    rw [continuousWithinAt_Icc_iff_Iic (by norm_num:(0:ℝ)<1),
      show Iic (1:ℝ)=insert 1 (Iio 1) by
        ext t
        simp only [mem_Iic,mem_insert_iff,mem_Iio]
        constructor
        · intro h;exact h.eq_or_lt
        · rintro (h|h) <;>linarith,
      continuousWithinAt_insert_self]
    simpa [ContinuousWithinAt,l21regular] using actual_l21_limit
  · have X:u<1:=lt_of_le_of_ne hu.2 H
    have P:0<f u:=by unfold f; nlinarith [mul_pos (sub_pos.mpr X) (show 0<1+u by linarith [hu.1])]
    have N:ContinuousAt n21 u:=by
      unfold n21
      exact continuousAt_id.mul (actual_flux21_jet (by linarith [hu.1])).continuousAt
    have C:ContinuousAt (fun t=>n21 t/f t) u:=N.div (actual_f_jet u).continuousAt P.ne'
    apply ContinuousAt.continuousWithinAt
    apply C.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds X] with t ht
    simp [l21regular,ht.ne]
def clamp(u:ℝ):ℝ:=max 0 (min 1 u)
theorem clamp_continuous:Continuous clamp:=continuous_const.max (continuous_const.min continuous_id)
theorem clamp_mem(u:ℝ):clamp u∈Icc (0:ℝ) 1:=⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem clamp_eq {u:ℝ}(hu:u∈Icc (0:ℝ) 1):clamp u=u:=by unfold clamp;rw [min_eq_right hu.2,max_eq_right hu.1]
def regularSlope(γ z u:ℝ):ℝ:=
    γ*bD (clamp u)+γ*z*dPoly (clamp u)+z^2*l2regular (clamp u)+γ*z^2*l21regular (clamp u)
theorem actual_regular_continuous(γ z:ℝ):Continuous (regularSlope γ z):=by
  have B:Continuous bD:=by unfold bD;fun_prop
  have D:Continuous dPoly:=by unfold dPoly;fun_prop
  have C:=l2_continuous.comp_continuous clamp_continuous clamp_mem
  have E:=l21_continuous.comp_continuous clamp_continuous clamp_mem
  exact ((((B.comp clamp_continuous).const_mul γ).add ((D.comp clamp_continuous).const_mul (γ*z))).add (C.const_mul (z^2))).add
    (E.const_mul (γ*z^2))
theorem actual_regular_split {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):
    z*(1-15*γ)*l1 u+regularSlope γ z u=L γ z u:=by
  unfold regularSlope
  rw [clamp_eq ⟨hu.1.le,hu.2.le⟩]
  unfold l2regular l21regular
  rw [if_neg hu.2.ne,if_neg hu.2.ne,←actual_l2_value hu,←actual_l21_value hu]
  unfold L l1 l11
  ring
def regularLog(γ z u:ℝ):ℝ:=∫t in 1..u, regularSlope γ z t
def amplitude(γ z u:ℝ):ℝ:=exp (regularLog γ z u)
def field(γ z u:ℝ):ℝ:=exp (-(z*(1-15*γ))/2*log (f u)+regularLog γ z u)
theorem actual_log_jet(γ z u:ℝ):HasDerivAt (regularLog γ z) (regularSlope γ z u) u:=by
  have C:=actual_regular_continuous γ z
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 1 u) (C.stronglyMeasurable.stronglyMeasurableAtFilter) C.continuousAt
theorem actual_horizon_unit(γ z:ℝ):amplitude γ z 1=1∧Continuous (amplitude γ z):=by
  constructor
  · simp [amplitude,regularLog]
  · exact Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun u=>(actual_log_jet γ z u).continuousAt)
theorem actual_field_jet {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)(γ z:ℝ):
    HasDerivAt (field γ z) (field γ z u*L γ z u) u:=by
  have E:HasDerivAt (fun t=>-(z*(1-15*γ))/2*log (f t)) (z*(1-15*γ)*l1 u) u:=by
    apply (((actual_f_jet u).log (interior_f hu).ne').const_mul (-(z*(1-15*γ))/2)).congr_deriv
    unfold l1 f at *
    ring
  have J:=(E.add (actual_log_jet γ z u)).exp
  rw [actual_regular_split hu γ z] at J
  exact J
#print axioms actual_l2_limit
#print axioms actual_l21_limit
#print axioms actual_horizon_unit
#print axioms actual_field_jet
end AdS5CFT4.Gauge.R4Tau
