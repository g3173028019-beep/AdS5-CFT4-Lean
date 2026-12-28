import AdS5CFT4.Gauge.BlackVolumeRenormalized
/-! Actual regular interior reflection coordinate for the
homogeneous volume branch. Since x=y², the square-root radial
turn singularity is removable in a signed coordinate y. This
is a local spacelike join, not a statement about all slices. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackVolume
open Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.NeutralScalar (F)
open AdS5CFT4.Gauge.Chaos (tortoise)
open scoped Interval Topology
def signedRadius(b y:ℝ):ℝ:=rad b (y^2)
def signedRadD(b y:ℝ):ℝ:=y/(2*signedRadius b y^3)
def interiorSlope(b y:ℝ):ℝ:=
    -mom b/(2*F (signedRadius b y)*signedRadius b y^3*sqrt (y^2+2*b-1))
def reflectedTime(b y:ℝ):ℝ:=∫u in (0:ℝ)..y,interiorSlope b u
theorem signed_radial_jet {b y:ℝ}(hb:0<b):
    HasDerivAt (signedRadius b) (signedRadD b y) y:=by
  have H:= (radial_jet (b:=b) (x:=y^2) (by positivity)).scomp y (hasDerivAt_pow 2 y)
  apply H.congr_deriv
  unfold signedRadD signedRadius radD
  simp only [smul_eq_mul]
  ring
theorem F_inside {r:ℝ}(h:0<r)(h1:r<1):F r<0:=by
  have Q:r^4<1:=by simpa using pow_lt_pow_left₀ h1 h.le (by decide:4≠0)
  unfold F
  apply sub_neg.mpr
  apply (lt_div_iff₀ (sq_pos_of_pos h)).2
  nlinarith
theorem interior_radius {b y:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hy:y^2<1-b):
    0<signedRadius b y∧signedRadius b y<1:=by
  have H:0<b+y^2:=by linarith [hb.1,sq_nonneg y]
  have A:0<signedRadius b y:=rad_pos H
  refine ⟨A,?_⟩
  by_contra Q
  have E:1≤signedRadius b y^4:=by
    simpa using pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) (not_lt.mp Q) 4
  rw [signedRadius,rad_pow4 H.le] at E
  linarith
theorem interior_cont {b y:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hy:y^2<1-b):
    ContinuousAt (interiorSlope b) y:=by
  obtain ⟨A,B⟩:=interior_radius hb hy
  have N:F (signedRadius b y)≠0:=(F_inside A B).ne
  have S:0<y^2+2*b-1:=by linarith [hb.1,sq_nonneg y]
  unfold interiorSlope F signedRadius rad at *
  fun_prop (disch:=first | assumption | positivity)
theorem interior_meas(b:ℝ):Measurable (interiorSlope b):=by
  unfold interiorSlope F signedRadius rad mom;fun_prop
theorem actual_reflection_tangent {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    HasDerivAt (reflectedTime b) (interiorSlope b 0) 0∧
    HasDerivAt (signedRadius b) 0 0:=by
  constructor
  · unfold reflectedTime
    have I:IntervalIntegrable (interiorSlope b) volume 0 0:=by simp
    exact intervalIntegral.integral_hasDerivAt_right I
      (interior_meas b).aestronglyMeasurable.stronglyMeasurableAtFilter
      (interior_cont hb (by simp;linarith [hb.2]))
  · simpa [signedRadD] using signed_radial_jet (b:=b) (y:=0) (by linarith [hb.1])
theorem turn_lapse {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    F (rad b 0)= -(mom b^2)/(rad b 0)^6:=by
  have A:0<rad b 0:=rad_pos (by linarith [hb.1])
  have E:=actual_discr hb (x:=0) (by norm_num)
  apply (eq_div_iff (pow_ne_zero _ A.ne')).2
  norm_num [discr] at E
  linarith
theorem reflected_spacelike {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    -F (signedRadius b 0)*(interiorSlope b 0)^2=1/(4*(2*b-1))∧
    0< -F (signedRadius b 0)*(interiorSlope b 0)^2:=by
  have P:=mom_pos hb
  have A:0<rad b 0:=rad_pos (by linarith [hb.1])
  have Q:0<2*b-1:=by linarith [hb.1]
  have S:=sqrt_pos.mpr Q
  have H:interiorSlope b 0=rad b 0^3/(2*mom b*sqrt (2*b-1)):=by
    unfold interiorSlope signedRadius
    norm_num
    rw [turn_lapse hb]
    field_simp [P.ne',A.ne',S.ne'] <;>ring
  have E:signedRadius b 0=rad b 0:=by simp [signedRadius]
  rw [H,E,turn_lapse hb]
  constructor
  · simp only [div_pow,mul_pow,sq_sqrt Q.le]
    field_simp [P.ne',A.ne',Q.ne'] <;>ring
  · simp only [neg_div,neg_neg]
    positivity
#print axioms signed_radial_jet
#print axioms actual_reflection_tangent
#print axioms reflected_spacelike
end AdS5CFT4.Gauge.BlackVolume
