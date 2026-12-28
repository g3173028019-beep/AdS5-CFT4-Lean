import AdS5CFT4.Moduli.SpatialCircleWoundF1
import AdS5CFT4.Moduli.D3EllipsoidPowerTail
import AdS5CFT4.Moduli.SpatialCircleKKGeometry
/-! Selected classical inward energy branch of the wound F1.
The actual coordinate-time radial speed follows from the original
canonical energy, and its near-cap travel time is a genuine finite
improper integral. This is not an interacting winding eigenstate or
a proof of smooth string evolution through its collapsing core. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.Wound
open Real Filter Set MeasureTheory
open scoped Topology Interval

def radialA(L H x:ℝ):ℝ:=(4*H^3+6*H^2*x+4*H*x^2+x^3)/L^4
theorem pot_factor(L H x:ℝ):pot L H (H+x)=x*radialA L H x:=by
  unfold pot radialA;ring

def inwardSpeed(L H W E r:ℝ):ℝ:=
  -sqrt (pot L H r*(1-W^2*pot L H r/E^2))
def timeDensity(L H W E x:ℝ):ℝ:=1/sqrt (pot L H (H+x)*(1-W^2*pot L H (H+x)/E^2))
def capCoeff(L H W E x:ℝ):ℝ:=1/sqrt (radialA L H x*(1-W^2*x*radialA L H x/E^2))
def tipCoeff(L H:ℝ):ℝ:=1/sqrt (4*H^3/L^4)

theorem inward_speed_energy {L H W E r:ℝ}(lp:0<L)(hp:0<H)(wp:0<W)(ep:0<E)
    (hr:H<r)(small:W^2*pot L H r/E^2<1):
    0<pot L H r-(inwardSpeed L H W E r)^2 ∧
      energy L H W r (inwardSpeed L H W E r)=E ∧ inwardSpeed L H W E r<0:=by
  have p:=pot_pos lp hp hr
  have gap:0<1-W^2*pot L H r/E^2:=sub_pos.mpr small
  have A:0<W*pot L H r/E:=by positivity
  have K:pot L H r-(inwardSpeed L H W E r)^2=(W*pot L H r/E)^2:=by
    rw [inwardSpeed,neg_sq,sq_sqrt (mul_nonneg p.le gap.le)]
    field_simp [ep.ne'] <;>ring
  constructor
  · rw [K];positivity
  · constructor
    · rw [exact_energy _ _ _ _ _ (by rw [K];positivity),K,sqrt_sq A.le]
      field_simp [wp.ne',ep.ne',p.ne'] <;>ring
    · unfold inwardSpeed
      exact neg_neg_of_pos (sqrt_pos.mpr (mul_pos p gap))

theorem small_eventual {L H W E:ℝ}(lp:0<L)(ep:0<E):
    ∀ᶠ x:ℝ in 𝓝[>]0,W^2*pot L H (H+x)/E^2<1:=by
  have C:Continuous (fun x:ℝ=>W^2*pot L H (H+x)/E^2):=by unfold pot;fun_prop
  have T:Tendsto (fun x:ℝ=>W^2*pot L H (H+x)/E^2) (𝓝[>] (0:ℝ))
      (𝓝 (W^2*pot L H (H+0)/E^2)):=C.continuousAt.continuousWithinAt.tendsto
  have Z:Tendsto (fun x:ℝ=>W^2*pot L H (H+x)/E^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa [pot] using T
  exact Z.eventually (eventually_lt_nhds (by norm_num: (0:ℝ)<1))

theorem coeff_limit {L H W E:ℝ}(lp:0<L)(hp:0<H)(ep:0<E):
    Tendsto (capCoeff L H W E) (𝓝[>] 0) (𝓝 (tipCoeff L H)):=by
  have C:Continuous (fun x:ℝ=>sqrt (radialA L H x*(1-W^2*x*radialA L H x/E^2))):=by
    unfold radialA;fun_prop
  have N:(sqrt (radialA L H 0*(1-W^2*0*radialA L H 0/E^2)))≠0:=by
    simp [radialA]
    positivity
  have T':ContinuousAt (capCoeff L H W E) 0:=continuousAt_const.div C.continuousAt N
  have J:Tendsto (capCoeff L H W E) (𝓝[>] (0:ℝ)) (𝓝 (capCoeff L H W E 0)):=
    T'.continuousWithinAt.tendsto
  simpa [capCoeff,tipCoeff,radialA] using J

theorem time_factor(L H W E:ℝ){x:ℝ}(xp:0<x):
    timeDensity L H W E x=capCoeff L H W E x*x^(-(1/2:ℝ)):=by
  unfold timeDensity capCoeff
  rw [pot_factor,show x*radialA L H x*(1-W^2*(x*radialA L H x)/E^2)=
      x*(radialA L H x*(1-W^2*x*radialA L H x/E^2)) by ring,
    sqrt_mul xp.le]
  have E':x^(-(1/2:ℝ))=1/sqrt x:=by
    simp [Real.rpow_neg xp.le,sqrt_eq_rpow,one_div,neg_div]
  rw [E']
  simp [one_div,mul_inv,mul_comm]

theorem true_finite_cap_time {L H W E:ℝ}(lp:0<L)(hp:0<H)(ep:0<E):
    (∀ᶠ ε in 𝓝[>](0:ℝ),IntervalIntegrable (timeDensity L H W E) volume 0 ε) ∧
    Tendsto (fun ε=>(∫x in (0:ℝ)..ε,timeDensity L H W E x)/sqrt ε)
      (𝓝[>]0) (𝓝 (2*tipCoeff L H)):=by
  have M:Measurable (timeDensity L H W E):=by unfold timeDensity pot;fun_prop
  have P:∀x,0<x→0≤timeDensity L H W E x:=fun x _=>by unfold timeDensity;positivity
  have lim:=coeff_limit (W:=W) lp hp ep
  have cp:0<tipCoeff L H:=by unfold tipCoeff;positivity
  have B:=AdS5CFT4.Moduli.Ellipsoid.weighted_power_bounds
    (p:=-(1/2:ℝ)) (lo:=0) (hi:=2*tipCoeff L H)
    (by norm_num) cp (by linarith) (by positivity) M P (fun x h=>time_factor L H W E h) lim
  refine ⟨B.mono (fun _ h=>h.1),?_⟩
  have T:=AdS5CFT4.Moduli.Ellipsoid.weighted_power_tail_limit
    (p:=-(1/2:ℝ)) (by norm_num) cp M P (fun x h=>time_factor L H W E h) lim
  convert T using 1 <;>norm_num [sqrt_eq_rpow] <;>ring

/-- The independently measured KK mass term diverges near the same
shrinking circle, while the genuine winding NG rest energy tends to zero. -/
theorem nonzero_KK_term_diverges {n:ℤ}(hn:n≠0):
    Tendsto (fun u:ℝ=>(2*(n:ℝ))^2/KK.f u) (𝓝[<] (1:ℝ)) atTop:=by
  have C:Continuous KK.f:=by unfold KK.f;fun_prop
  have J:Tendsto KK.f (𝓝[<] (1:ℝ)) (𝓝 (KK.f 1)):=C.continuousAt.continuousWithinAt.tendsto
  have H:Tendsto KK.f (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [KK.f] using J
    · filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)),
        (eventually_gt_nhds (by norm_num:(0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with u h1 h0
      exact KK.f_pos ⟨h0,h1⟩
  have hn':(n:ℝ)≠0:=by exact_mod_cast hn
  simpa only [div_eq_mul_inv,Pi.inv_apply] using H.inv_tendsto_nhdsGT_zero.const_mul_atTop
    (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hn'))

#print axioms inward_speed_energy
#print axioms true_finite_cap_time
#print axioms nonzero_KK_term_diverges
end AdS5CFT4.Moduli.SpatialCircle.Wound
