import AdS5CFT4.Gauge.BlackVolumeTurn
/-! Bind the signed regular turn to the actual integrated EF
branch, not just a smooth candidate sharing its tangent. The
real static clock is used only in the interior neighborhood,
where the lapse is nonzero. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackVolume
open Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.NeutralScalar (F)
open AdS5CFT4.Gauge.Chaos (tortoise)
open scoped Interval Topology
theorem tortoise_inside_jet {r:ℝ}(hr:0<r)(h1:r<1):HasDerivAt tortoise (1/F r) r:=by
  have A:r-1≠0:=sub_ne_zero.mpr h1.ne
  have B:r+1≠0:=by linarith
  have C:(r-1)/(r+1)≠0:=div_ne_zero A B
  have D:F r≠0:=(F_inside hr h1).ne
  have E:r^4-1≠0:=by
    have H:r^4<1:=by simpa using pow_lt_pow_left₀ h1 hr.le (by decide:4≠0)
    exact sub_ne_zero.mpr H.ne
  have X:=hasDerivAt_id' r
  have J:=(((((X.sub_const 1).div (X.add_const 1) B).log C).div_const 4)).add ((hasDerivAt_arctan r).div_const 2)
  apply J.congr_deriv
  simp only [Pi.div_apply,id_eq]
  unfold F
  field_simp [A,B,C,hr.ne',E,show r^2+1≠0 by positivity,show 1+r^2≠0 by positivity] <;>ring
theorem actual_static_jet {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x)(hr:rad b x<1):
    HasDerivAt (finiteClock b) (-mom b*radD b x/(F (rad b x)*sqrt (discr b x))) x:=by
  have A:0<rad b x:=rad_pos (by linarith [hb.1])
  have N:F (rad b x)≠0:=(F_inside A hr).ne
  have P:=mom_pos hb
  have S:=sqrt_pos.mpr (discr_pos hb hx)
  have J:=((actual_time_curve hb hx).add_const (tortoise (rad b 0))).sub
     ((tortoise_inside_jet A hr).scomp x (radial_jet (b:=b) (x:=x) (by linarith [hb.1])))
  apply J.congr_deriv
  rw [←(actual_volume_time hb hx).1]
  change EFvelocity b x*radD b x-radD b x*(1/F (rad b x))=_
  have H:F (rad b x)=(discr b x-mom b^2)/rad b x^6:=by
    apply (eq_div_iff (pow_ne_zero _ A.ne')).2
    linarith [actual_discr hb hx.le]
  have D:discr b x-mom b^2≠0:=by
    intro E
    rw [E,zero_div] at H
    exact N H
  rw [H]
  unfold EFvelocity
  rw [←sq_sqrt (discr_pos hb hx).le]
  simp only [sqrt_sq (sqrt_nonneg _)]
  field_simp [A.ne',S.ne',show sqrt (discr b x)+mom b≠0 by positivity,D,
    show sqrt (discr b x)^2-mom b^2≠0 by rwa [sq_sqrt (discr_pos hb hx).le] ] <;>ring
theorem actual_signed_time_jet {b y:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hy:0<y)(H:y^2<1-b):
    HasDerivAt (fun y=>finiteClock b (y^2)) (interiorSlope b y) y:=by
  obtain ⟨A,B⟩:=interior_radius hb H
  have N:F (signedRadius b y)≠0:=(F_inside A B).ne
  have S:0<y^2+2*b-1:=by linarith [hb.1,sq_nonneg y]
  apply ((actual_static_jet hb (sq_pos_of_pos hy) B).scomp y (hasDerivAt_pow 2 y)).congr_deriv
  unfold interiorSlope signedRadius radD discr
  rw [sqrt_mul (sq_nonneg y),sqrt_sq hy.le]
  simp only [smul_eq_mul,Nat.cast_ofNat,show (2-1:ℕ)=1 by decide,pow_one]
  field_simp [hy.ne',A.ne',N,(sqrt_pos.mpr S).ne'] <;>ring
theorem bound_time_cont {b y:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hy:0<y)(h:y^2<1-b):
    ContinuousOn (fun z=>finiteClock b (z^2)) (Icc 0 y):=by
  have I:IntegrableOn (timeKernel b) (uIcc 0 (y^2)):=by
    rw [uIcc_of_le (sq_nonneg y),integrableOn_Icc_iff_integrableOn_Ioc]
    exact (all_time_integrable hb).mono_set Ioc_subset_Ioi_self
  have C:ContinuousOn (timeCurve b) (uIcc 0 (y^2)):=intervalIntegral.continuousOn_primitive_interval I
  have R:ContinuousOn (fun z:ℝ=>z^2) (Icc 0 y):=by fun_prop
  have P:MapsTo (fun z:ℝ=>z^2) (Icc 0 y) (uIcc 0 (y^2)):=by
    intro z hz
    rw [uIcc_of_le (sq_nonneg y)]
    exact ⟨sq_nonneg z,pow_le_pow_left₀ hz.1 hz.2 2⟩
  have T:ContinuousOn (fun z=>tortoise (rad b (z^2))) (Icc 0 y):=by
    intro z hz
    have z2:z^2<1-b:=(pow_le_pow_left₀ hz.1 hz.2 2).trans_lt h
    obtain ⟨A,B⟩:=interior_radius hb z2
    have G:ContinuousAt (fun z:ℝ=>rad b (z^2)) z:=by unfold rad;fun_prop
    exact (ContinuousAt.comp (f:=fun z:ℝ=>rad b (z^2)) (tortoise_cont A B.ne) G).continuousWithinAt
  exact (((C.comp R P).add continuousOn_const).sub T)
theorem actual_join {b y:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hy:0<y)(h:y^2<1-b):
    reflectedTime b y=finiteClock b (y^2):=by
  have C:ContinuousOn (interiorSlope b) (Icc 0 y):=by
    intro t ht
    have H:t^2<1-b:=(pow_le_pow_left₀ ht.1 ht.2 2).trans_lt h
    exact (interior_cont hb H).continuousWithinAt
  have D(z:ℝ)(hz:z∈Ioo (0:ℝ) y):HasDerivAt (fun z=>finiteClock b (z^2)) (interiorSlope b z) z:=
    actual_signed_time_jet hb hz.1 ((pow_le_pow_left₀ hz.1.le hz.2.le 2).trans_lt h)
  unfold reflectedTime
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.le (bound_time_cont hb hy h) D (C.intervalIntegrable_of_Icc hy.le)]
  simp [finiteClock,timeCurve]
#print axioms actual_static_jet
#print axioms actual_signed_time_jet
#print axioms actual_join
end AdS5CFT4.Gauge.BlackVolume
