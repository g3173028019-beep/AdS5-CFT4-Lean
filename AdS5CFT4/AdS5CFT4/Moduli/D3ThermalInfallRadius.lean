import AdS5CFT4.Moduli.D3ThermalInfallLevel
/-! Explicit genuine proper-time radial trajectory. The exact energy
level has discriminant k(R0⁴−r⁴), so proper time squares are linear in
R0⁴−r⁴. The specified horizon is reached at finite positive time. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter Set
open scoped Topology

def fallScale(T L H R0:ℝ):ℝ:=4*L^6*gapSlope T L H R0/T^2
def fallTime(T L H R0:ℝ):ℝ:=sqrt ((R0^4-H^4)/fallScale T L H R0)
def fallRadius(T L H R0 τ:ℝ):ℝ:=sqrt (sqrt (R0^4-fallScale T L H R0*τ^2))
def areaMass(T L R:ℝ):ℝ:=T*R^3/L^3

theorem fallScale_pos {T L H R0:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0):0<fallScale T L H R0:=by
  unfold fallScale
  exact div_pos (mul_pos (by positivity) (gapSlope_pos tp lp hp rr)) (by positivity)
theorem fallTime_pos {T L H R0:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0):0<fallTime T L H R0:=by
  unfold fallTime
  exact sqrt_pos.mpr (div_pos (sub_pos.mpr (pow_lt_pow_left₀ rr hp.le (by decide))) (fallScale_pos tp lp hp rr))
theorem fallTime_squared {T L H R0:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0):
    fallScale T L H R0*fallTime T L H R0^2=R0^4-H^4:=by
  have s:=fallScale_pos tp lp hp rr
  unfold fallTime
  rw [sq_sqrt (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp.le rr.le 4)) s.le)]
  field_simp [s.ne']

theorem fallRadius_fourth {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    H≤fallRadius T L H R0 τ ∧ fallRadius T L H R0 τ≤R0∧
    fallRadius T L H R0 τ^4=R0^4-fallScale T L H R0*τ^2:=by
  have s:=fallScale_pos tp lp hp rr
  have k:=fallTime_squared tp lp hp rr
  have q:τ^2≤fallTime T L H R0^2:=pow_le_pow_left₀ τn τh 2
  have b:H^4≤R0^4-fallScale T L H R0*τ^2:=by nlinarith
  have d:R0^4-fallScale T L H R0*τ^2≤R0^4:=by nlinarith [mul_nonneg s.le (sq_nonneg τ)]
  have z:0≤R0^4-fallScale T L H R0*τ^2:=le_trans (by positivity) b
  have en:fallRadius T L H R0 τ^4=R0^4-fallScale T L H R0*τ^2:=by
    unfold fallRadius
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt z]
  have rnon:0≤fallRadius T L H R0 τ:=sqrt_nonneg _
  refine ⟨?_,?_,en⟩
  · by_contra! h
    have lt:=pow_lt_pow_left₀ h rnon (by decide:4≠0)
    linarith
  · by_contra! h
    have lt:=pow_lt_pow_left₀ h (hp.trans rr).le (by decide:4≠0)
    linarith

theorem fallRadius_endpoints {T L H R0:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0):
    fallRadius T L H R0 0=R0∧fallRadius T L H R0 (fallTime T L H R0)=H:=by
  have t:=fallTime_pos tp lp hp rr
  obtain ⟨a,b,c⟩:=fallRadius_fourth tp lp hp rr (by norm_num:0≤(0:ℝ)) t.le
  obtain ⟨d,e,f⟩:=fallRadius_fourth tp lp hp rr t.le le_rfl
  norm_num at c
  constructor
  · by_contra! h
    have lt:=lt_of_le_of_ne b h
    have l:=pow_lt_pow_left₀ lt (hp.le.trans a) (by decide:4≠0)
    linarith
  · rw [fallTime_squared tp lp hp rr,sub_sub_cancel] at f
    by_contra! h
    have lt:=lt_of_le_of_ne d (Ne.symm h)
    have l:=pow_lt_pow_left₀ lt hp.le (by decide:4≠0)
    linarith

theorem actual_fall_radial_derivative {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    HasDerivAt (fallRadius T L H R0)
      (-fallScale T L H R0*τ/(2*fallRadius T L H R0 τ^3)) τ:=by
  obtain ⟨lo,hi,eq⟩:=fallRadius_fourth tp lp hp rr τn τh
  have rp:=hp.trans_le lo
  have p:0<R0^4-fallScale T L H R0*τ^2:=by rw [←eq];positivity
  have e:sqrt (R0^4-fallScale T L H R0*τ^2)=fallRadius T L H R0 τ^2:=by
    unfold fallRadius
    rw [sq_sqrt (sqrt_nonneg _)]
  unfold fallRadius
  apply (((((hasDerivAt_id τ).pow 2).const_mul (fallScale T L H R0)).const_sub (R0^4)).sqrt p.ne').sqrt
    (sqrt_pos.mpr p).ne' |>.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq,Pi.pow_apply]
  change _= -fallScale T L H R0*τ/(2*fallRadius T L H R0 τ^3)
  rw [e,sqrt_sq rp.le,mul_one]
  change -(fallScale T L H R0*(2*τ))/(2*fallRadius T L H R0 τ^2)/(2*fallRadius T L H R0 τ)=_
  field_simp [rp.ne'] <;>ring

theorem actual_proper_radial_branch {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    HasDerivAt (fallRadius T L H R0)
      (-sqrt (radialDisc T L H R0 (fallRadius T L H R0 τ))/areaMass T L (fallRadius T L H R0 τ)) τ:=by
  obtain ⟨lo,hi,e⟩:=fallRadius_fourth tp lp hp rr τn τh
  have k:=gapSlope_pos tp lp hp rr
  have rp:=hp.trans_le lo
  have d:sqrt (radialDisc T L H R0 (fallRadius T L H R0 τ))=2*L^3*gapSlope T L H R0*τ/T:=by
    rw [exact_discriminant lp hp rr lo,e,sub_sub_cancel]
    apply (sqrt_eq_iff_eq_sq (mul_nonneg k.le (mul_nonneg (fallScale_pos tp lp hp rr).le (sq_nonneg τ)))
      (div_nonneg (mul_nonneg (mul_nonneg (by positivity) k.le) τn) tp.le)).mpr
    unfold fallScale
    ring
  apply (actual_fall_radial_derivative tp lp hp rr τn τh).congr_deriv
  rw [d]
  unfold fallScale areaMass
  field_simp [tp.ne',lp.ne',rp.ne'];ring
#print axioms fallRadius_endpoints
#print axioms actual_proper_radial_branch
end AdS5CFT4.Moduli.ThermalProbe
