import AdS5CFT4.Moduli.D3EllipsoidBallUVChart
/-! Exact rationalization of the finite-cutoff hemisphere difference
and real scaling to a unit interval. This avoids linearizing a
singular area density prior to subtracting the vacuum. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Set Filter MeasureTheory
open scoped Interval Topology

def varianceRead (L:ℝ)(a:R6)(z:ℝ):ℝ:=(areaBz L a z-1)/z^4
def unitWeight(t:ℝ):ℝ:=t*(sqrt (1-t^2))^3
def UVKernel (L:ℝ)(a:R6)(R t:ℝ):ℝ:=
    unitWeight t*varianceRead L a (R*t)/(sqrt (areaBz L a (R*t)*(1-t^2)+t^2)+1)

theorem exact_area_difference {L R z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (zp:0<z)(le:z≤R):
    warpBallDensity L R a z-vacBallDensity R z=
      (hemiRho R z)^3*z*varianceRead L a z/
        (sqrt (areaBz L a z*(R^2-z^2)+z^2)+R):=by
  have p:0≤R^2-z^2:=by nlinarith
  have Bp:0<areaBz L a z:=(actual_radialB an (areaRadius_spec Lp an az zp).1).1
  have H:0≤areaBz L a z*(R^2-z^2)+z^2:=by positivity
  let s:=sqrt (areaBz L a z*(R^2-z^2)+z^2)
  have D:0<s+R:=add_pos_of_nonneg_of_pos (sqrt_nonneg _) (zp.trans_le le)
  have E:s^2=areaBz L a z*(R^2-z^2)+z^2:=sq_sqrt H
  have A:hemiRho R z^2=R^2-z^2:=sq_sqrt p
  have K:s-R=(areaBz L a z-1)*(hemiRho R z)^2/(s+R):=by
    apply (eq_div_iff D.ne').mpr
    rw [A]
    nlinarith
  unfold warpBallDensity vacBallDensity varianceRead
  change hemiRho R z/z^3*s-hemiRho R z/z^3*R=_
  rw [←mul_sub,K]
  change _=hemiRho R z^3*z*((areaBz L a z-1)/z^4)/(s+R)
  field_simp [zp.ne',D.ne'] <;>ring

theorem exact_unit_scaling {L R t:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (Rp:0<R)(tp:0<t)(tle:t≤1):
    (warpBallDensity L R a (R*t)-vacBallDensity R (R*t))*R=R^4*UVKernel L a R t:=by
  have z:0<R*t:=mul_pos Rp tp
  have zr:R*t≤R:=by nlinarith
  have E:hemiRho R (R*t)=R*sqrt (1-t^2):=by
    unfold hemiRho
    rw [show R^2-(R*t)^2=R^2*(1-t^2) by ring,sqrt_mul (sq_nonneg R),sqrt_sq Rp.le]
  have H:sqrt (areaBz L a (R*t)*(R^2-(R*t)^2)+(R*t)^2)=
      R*sqrt (areaBz L a (R*t)*(1-t^2)+t^2):=by
    rw [show areaBz L a (R*t)*(R^2-(R*t)^2)+(R*t)^2=
      R^2*(areaBz L a (R*t)*(1-t^2)+t^2) by ring,sqrt_mul (sq_nonneg R),sqrt_sq Rp.le]
  rw [exact_area_difference Lp an az z zr,E,H]
  unfold UVKernel unitWeight
  have p:0<sqrt (areaBz L a (R*t)*(1-t^2)+t^2)+1:=by positivity
  rw [show R*sqrt (areaBz L a (R*t)*(1-t^2)+t^2)+R=
    R*(sqrt (areaBz L a (R*t)*(1-t^2)+t^2)+1) by ring]
  field_simp [Rp.ne',p.ne'] <;>ring

theorem unit_weight_integral:(∫t in (0:ℝ)..1,unitWeight t)=1/5:=by
  let f:ℝ→ℝ:=fun t=> -(sqrt (1-t^2))^5/5
  have C:Continuous f:=by dsimp [f];fun_prop
  have I:Continuous unitWeight:=by unfold unitWeight;fun_prop
  have D:∀ t∈Ioo (0:ℝ) 1,HasDerivAt f (unitWeight t) t:=by
    intro t ht
    have P:0<1-t^2:=by nlinarith [ht.1,ht.2]
    have A:HasDerivAt (fun t:ℝ=>1-t^2) (-2*t) t:=by
      simpa using (hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_pow 2 t)
    have J:=(((A.sqrt P.ne').pow 5).neg).div_const 5
    apply J.congr_deriv
    have E:sqrt (1-t^2)≠0:=(sqrt_pos.2 P).ne'
    unfold unitWeight
    field_simp [E] <;>ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C.continuousOn D
    (I.intervalIntegrable _ _)]
  norm_num [f]

theorem scaled_cutoff_difference {L R ε:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (ep:0<ε)(er:ε<R):
    wallBallTrial L R ε a-vacBallTrial L R ε=
       (4*Real.pi*L^3*R^4)*(∫t in (ε/R)..1,UVKernel L a R t):=by
  have Rp:=ep.trans er
  have C:ContinuousOn (warpBallDensity L R a) (Icc ε R):=fun z hz=>
    (warp_density_cont Lp an az (ep.trans_le hz.1) R).continuousWithinAt
  have V:ContinuousOn (vacBallDensity R) (Icc ε R):=fun z hz=>
    (vac_density_cont (ep.trans_le hz.1) R).continuousWithinAt
  unfold wallBallTrial vacBallTrial
  rw [←mul_sub,←intervalIntegral.integral_sub (C.intervalIntegrable_of_Icc er.le) (V.intervalIntegrable_of_Icc er.le)]
  let f:=fun z=>warpBallDensity L R a z-vacBallDensity R z
  have E:=intervalIntegral.smul_integral_comp_mul_left (a:=ε/R) (b:=1) f R
  simp only [smul_eq_mul,mul_one,show R*(ε/R)=ε by field_simp [Rp.ne'] ] at E
  rw [←E,←intervalIntegral.integral_const_mul]
  have Q:(∫t in ε/R..1,R*f (R*t))=∫t in ε/R..1,R^4*UVKernel L a R t:=by
    apply intervalIntegral.integral_congr_Ioo_of_le (by simpa using (div_le_iff₀ Rp).mpr (show ε≤1*R by simpa using er.le))
    intro t ht
    have tp:0<t:=lt_trans (div_pos ep Rp) ht.1
    change R*f (R*t)=R^4*UVKernel L a R t
    rw [mul_comm R]
    exact exact_unit_scaling Lp an az Rp tp ht.2.le
  rw [Q,intervalIntegral.integral_const_mul]
  ring

#print axioms exact_area_difference
#print axioms exact_unit_scaling
#print axioms unit_weight_integral
#print axioms scaled_cutoff_difference
end AdS5CFT4.Moduli.Ellipsoid
