import AdS5CFT4.Moduli.SpatialCircleStringGeometry
/-! Integrate the actual calibrated optical length and the regulated
radial-segment bound. Two mass subtractions R can be made without
sacrificing the lower bound, uniformly in UV cutoff. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.String
open Real Filter Set MeasureTheory
open scoped Interval Topology

theorem inv_four_integrable {m R:ℝ}(mp:0<m)(mr:m≤R):
    IntervalIntegrable (fun r:ℝ=>1/r^4) volume m R:=by
  have H:ContinuousOn (fun r:ℝ=>1/r^4) (Icc m R):=
    continuousOn_const.div (continuous_id.pow 4).continuousOn
      (fun r hr=>by change r^4≠0; exact pow_ne_zero _ (mp.trans_le hr.1).ne')
  exact H.intervalIntegrable_of_Icc mr

theorem inv_four_integral {m R:ℝ}(mp:0<m)(mr:m≤R):
    (∫r in m..R,1/r^4)=(1/m^3-1/R^3)/3:=by
  have h: (0:ℝ)∉uIcc m R:=by
    rw [uIcc_of_le mr]
    exact fun e=>not_le_of_gt mp e.1
  calc
    _=∫r in m..R,r^(-4:ℤ):=by simp [zpow_neg,one_div]
    _=_:=by rw [integral_zpow (Or.inr ⟨by norm_num,h⟩)]; norm_num [zpow_neg]; ring

theorem vertical_cont {H m R:ℝ}(hp:0<H)(hm:H<m):
    ContinuousOn (vertical H) (Icc m R):=by
  have h:ContinuousOn (fun r:ℝ=>H/r) (Icc m R):=
    continuousOn_const.div continuousOn_id (fun r hr=>(hp.trans hm |>.trans_le hr.1).ne')
  have w:ContinuousOn (Black.wcut H) (Icc m R):=by
    unfold Black.wcut
    exact (continuousOn_const.sub (h.pow 4)).sqrt
  unfold vertical
  exact continuousOn_const.div w (fun _ hr=>(Black.wcut_pos hp (hm.trans_le hr.1)).ne')

theorem vertical_integrable {H m R:ℝ}(hp:0<H)(hm:H<m)(mr:m≤R):
    IntervalIntegrable (vertical H) volume m R:=
  (vertical_cont hp hm).intervalIntegrable_of_Icc mr

theorem radial_calibration_integral {m R:ℝ}(mp:0<m)(mr:m≤R):
    (∫r in m..R,1-(m/r)^4)≥R-4*m/3:=by
  have f (r:ℝ): (m/r)^4=m^4*(1/r^4):=by rw [div_pow];ring
  simp_rw [f]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((inv_four_integrable mp mr).const_mul _),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,inv_four_integral mp mr]
  have rp:=mp.trans_le mr
  have h:R-m-m^4*((1/m^3-1/R^3)/3)=R-4*m/3+m^4/(3*R^3):=by
    field_simp [mp.ne',rp.ne'];ring
  simp only [smul_eq_mul,mul_one]
  rw [h]
  linarith [show 0≤m^4/(3*R^3) by positivity]

theorem radial_tail_integral {H m R:ℝ}(hp:0<H)(hm:H<m)(mr:m≤R):
    (∫r in m..R,vertical H r)≤R-m+H^4/(3*Black.wcut H m*m^3):=by
  have mp:=hp.trans hm
  have wp:=Black.wcut_pos hp hm
  let a:=H^4/(Black.wcut H m)
  have i:(IntervalIntegrable (fun r:ℝ=>1+a*(1/r^4)) volume m R):=
    intervalIntegrable_const.add ((inv_four_integrable mp mr).const_mul a)
  have b (r:ℝ)(hr:r∈Icc m R):vertical H r≤1+a*(1/r^4):=by
    have hb:=vertical_tail hp hm hr.1
    unfold a
    simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,add_comm] using (sub_le_iff_le_add.mp hb)
  have h:=intervalIntegral.integral_mono_on mr (vertical_integrable hp hm mr) i b
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((inv_four_integrable mp mr).const_mul a),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,inv_four_integral mp mr] at h
  have e:(R-m)*1+a*((1/m^3-1/R^3)/3)=R-m+H^4/(3*Black.wcut H m*m^3)-a/(3*R^3):=by
    unfold a;ring
  simp only [smul_eq_mul] at h
  rw [e] at h
  have an:0≤a/(3*R^3):=by unfold a;positivity [mp.trans_le mr]
  linarith

/-- All nonnegative-slope radial graph branches with genuine integrable
NG length, independent of a particular stationary solution. -/
theorem branch_lower {L H m R:ℝ}(lp:0<L)(hp:0<H)(hm:H<m)(mr:m≤R)
    (v:ℝ→ℝ)(vp:∀r∈Icc m R,0≤v r)
    (iv:IntervalIntegrable v volume m R)
    (ie:IntervalIntegrable (fun r=>optical L H r (v r) 1) volume m R):
    (∫r in m..R,optical L H r (v r) 1)≥horizontal L m*(∫r in m..R,v r)+R-4*m/3:=by
  have mp:=hp.trans hm
  have h:ContinuousOn (fun r:ℝ=>m/r) (Icc m R):=
    continuousOn_const.div continuousOn_id (fun r hr=>(mp.trans_le hr.1).ne')
  have hc:ContinuousOn (fun r:ℝ=>1-(m/r)^4) (Icc m R):=continuousOn_const.sub (h.pow 4)
  have ic:=hc.intervalIntegrable_of_Icc (μ:=volume) mr
  have im:= (iv.const_mul (horizontal L m)).add ic
  have b(r:ℝ)(hr:r∈Icc m R):
      horizontal L m*v r+(1-(m/r)^4)≤optical L H r (v r) 1:=by
    have e:=calibrated_speed lp hp hm hr.1 (vp r hr)
    linarith
  have e:=intervalIntegral.integral_mono_on mr im ie b
  rw [intervalIntegral.integral_add (iv.const_mul _) ic,intervalIntegral.integral_const_mul] at e
  linarith [radial_calibration_integral mp mr]

theorem vertical_branch_exact {L H r:ℝ}(hp:0<H)(hr:H<r):optical L H r 0 1=vertical H r:=by
  unfold optical
  rw [mul_zero,zero_pow (by decide),zero_add,mul_one,Real.sqrt_sq]
  exact (vertical_ge_one hp hr).trans' (by norm_num)

#print axioms radial_calibration_integral
#print axioms radial_tail_integral
#print axioms branch_lower
end AdS5CFT4.Moduli.SpatialCircle.String
