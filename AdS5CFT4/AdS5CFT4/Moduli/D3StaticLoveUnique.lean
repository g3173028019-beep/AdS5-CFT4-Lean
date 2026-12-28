import AdS5CFT4.Moduli.D3StaticLoveRadial
/-! Exterior uniqueness for the horizon-regular static scalar.
We require a finite smooth radial jet at the nonextremal horizon
(the class appropriate for regular static scalar in ingoing
coordinates). A singular static logarithmic solution is not
included. The actual Wronskian and quotient derivative give the
result without an assumed Frobenius uniqueness theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Real Set Filter
open scoped Topology

theorem const_from_tip(h:ℝ)(f:ℝ→ℝ)(hc:ContinuousAt f h)
    (hf:∀t>h,HasDerivAt f 0 t){r:ℝ}(hr:h<r):f r=f h:=by
  have hconst:∀t>h,f t=f r:=by
    intro t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz=>(hf z hz).differentiableAt.differentiableWithinAt)
      (fun z hz=>(hf z hz).deriv) ht hr
  have T:Tendsto f (𝓝[>] h) (𝓝 (f r)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi h)] with t ht
    exact (hconst t ht).symm
  exact tendsto_nhds_unique T hc.continuousWithinAt.tendsto

theorem p_pos {h r:ℝ}(hp:0<h)(hr:h<r):0<p (h^4) r:=by
  have E:h^4<r^4:=pow_lt_pow_left₀ hr hp.le (by norm_num)
  unfold p
  nlinarith [mul_pos (hp.trans hr) (sub_pos.mpr E)]

def W(n:ℕ)(h:ℝ)(u v:ℝ→ℝ)(r:ℝ):ℝ:=
    staticMode n (h^4) r*(p (h^4) r*v r)-u r*(p (h^4) r*modeSlope n (h^4) r)

theorem wronskian_jet(n:ℕ){h:ℝ}(hp:0<h)(u v:ℝ→ℝ){r:ℝ}
    (hu:HasDerivAt u (v r) r)
    (flux:HasDerivAt (fun r=>p (h^4) r*v r) (16*r^3*((n:ℝ)*(n+1))*u r) r):
    HasDerivAt (W n h u v) 0 r:=by
  unfold W
  apply (((static_mode_jet n (h^4) r).mul flux).sub
    (hu.mul (actual_mode_flux_jet n (pow_pos hp 4) r))).congr_deriv
  ring

theorem tip_wronskian_zero(n:ℕ){h:ℝ}(hp:0<h)(u v:ℝ→ℝ)
    (uc:ContinuousAt u h)(vc:ContinuousAt v h)
    (hu:∀r>h,HasDerivAt u (v r) r)
    (flux:∀r>h,HasDerivAt (fun r=>p (h^4) r*v r) (16*r^3*((n:ℝ)*(n+1))*u r) r)
    {r:ℝ}(hr:h<r):W n h u v r=0:=by
  have P:ContinuousAt (staticMode n (h^4)) h:=(static_mode_jet n (h^4) h).continuousAt
  have Q:ContinuousAt (fun r=>p (h^4) r*modeSlope n (h^4) r) h:=
    (actual_mode_flux_jet n (pow_pos hp 4) h).continuousAt
  have R:ContinuousAt (p (h^4)) h:=by unfold p;fun_prop
  have C:ContinuousAt (W n h u v) h:=(P.mul (R.mul vc)).sub (uc.mul Q)
  rw [const_from_tip h _ C (fun t ht=>wronskian_jet n hp u v (hu t ht) (flux t ht)) hr]
  unfold W p
  ring

theorem regular_solution_unique(n:ℕ){h:ℝ}(hp:0<h)(u v:ℝ→ℝ)
    (uc:ContinuousAt u h)(vc:ContinuousAt v h)
    (hu:∀r>h,HasDerivAt u (v r) r)
    (flux:∀r>h,HasDerivAt (fun r=>p (h^4) r*v r) (16*r^3*((n:ℝ)*(n+1))*u r) r)
    {r:ℝ}(hr:h<r):u r=u h*staticMode n (h^4) r:=by
  let R:=fun r=>u r/staticMode n (h^4) r
  have C:ContinuousAt R h:=uc.div (static_mode_jet n (h^4) h).continuousAt
    (actual_exterior_positive n hp le_rfl).ne'
  have J:∀t>h,HasDerivAt R 0 t:=by
    intro t ht
    apply ((hu t ht).div (static_mode_jet n (h^4) t) (actual_exterior_positive n hp ht.le).ne').congr_deriv
    have Z:=tip_wronskian_zero n hp u v uc vc hu flux ht
    unfold W at Z
    have H:v t*staticMode n (h^4) t-u t*modeSlope n (h^4) t=0:=by
      apply mul_left_cancel₀ (p_pos hp ht).ne'
      rw [mul_zero]
      linear_combination Z
    rw [H,zero_div]
  have e:=const_from_tip h R C J hr
  unfold R at e
  rw [horizon_normal n hp,div_one] at e
  exact (div_eq_iff (actual_exterior_positive n hp hr.le).ne').mp e

#print axioms const_from_tip
#print axioms wronskian_jet
#print axioms tip_wronskian_zero
#print axioms regular_solution_unique
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
