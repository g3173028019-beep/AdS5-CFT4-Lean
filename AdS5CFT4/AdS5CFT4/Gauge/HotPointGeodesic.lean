import AdS5CFT4.Gauge.NeutralScalarLorentz
/-! Equal-Euclidean-time point-particle geodesic in the actual
neutral planar AdS5 black D3 metric, not an RT strip or F1
worldsheet. Dimensionless L=H=1. Turning radius a>1, compact
z=1−a²/r², with two exterior half-branches z∈(0,1). -/
noncomputable section
namespace AdS5CFT4.Gauge.HotPoint
open Real Set
open AdS5CFT4.Gauge.NeutralScalar (F)
def radius(a z:ℝ):ℝ:=a/sqrt (1-z)
def radiusD(a z:ℝ):ℝ:=a/(2*(1-z)*sqrt (1-z))
def gap(a z:ℝ):ℝ:=1-(1-z)^2/a^4
def slope(a z:ℝ):ℝ:=1/(2*a*sqrt z*sqrt (gap a z))
def lengthDensity(a z:ℝ):ℝ:=1/(2*(1-z)*sqrt z*sqrt (gap a z))
theorem gap_pos {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):0<gap a z:=by
  have G:(1-z)^2<1:=by
    have T:1-z<1:=by linarith [hz.1]
    simpa using pow_lt_pow_left₀ T (sub_nonneg.mpr hz.2.le) (by decide:2≠0)
  have A:1<a^4:=by simpa using pow_lt_pow_left₀ ha (by norm_num:0≤(1:ℝ)) (by decide:4≠0)
  unfold gap
  exact sub_pos.mpr ((div_lt_one (by positivity:0<a^4)).2 (G.trans A))
theorem slope_pos {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):0<slope a z:=by
  have A:0<a:=by linarith
  unfold slope;positivity [hz.1,gap_pos ha hz]
theorem actual_radius {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):
    radius a z>a∧radius a z^2=a^2/(1-z)∧F (radius a z)=a^2/(1-z)*gap a z:=by
  have A:0<a:=by linarith
  have Z:0<1-z:=sub_pos.mpr hz.2
  have S:0<sqrt (1-z):=sqrt_pos.mpr Z
  have Q:sqrt (1-z)^2=1-z:=sq_sqrt Z.le
  have U:sqrt (1-z)<1:=by
    simpa only [sqrt_one] using sqrt_lt_sqrt Z.le (show 1-z<1 by linarith [hz.1])
  refine ⟨?_,?_,?_⟩
  · unfold radius
    apply (lt_div_iff₀ S).2
    nlinarith [mul_lt_mul_of_pos_left U A]
  · unfold radius
    rw [div_pow,Q]
  · unfold F radius gap
    rw [div_pow,Q]
    field_simp [Z.ne',A.ne'] <;>ring
theorem actual_radial_jet {a z:ℝ}(hz:z∈Ioo (0:ℝ) 1):
    HasDerivAt (radius a) (radiusD a z) z:=by
  have Z:0<1-z:=sub_pos.mpr hz.2
  have S:0<sqrt (1-z):=sqrt_pos.mpr Z
  have Q:sqrt (1-z)^2=1-z:=sq_sqrt Z.le
  have R:=(((hasDerivAt_id' z).const_sub 1).sqrt Z.ne')
  apply ((hasDerivAt_const z a).div R S.ne').congr_deriv
  unfold radiusD
  field_simp [S.ne',Z.ne']
  rw [Q]
  ring
/-- Literal induced point-particle length, from the actual
spatial slice g_rr=1/F,g_xx=r². -/
def measuredLength(a z v:ℝ):ℝ:=sqrt (radiusD a z^2/F (radius a z)+radius a z^2*v^2)
theorem actual_length {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):
    measuredLength a z (slope a z)=lengthDensity a z:=by
  obtain ⟨_,R,F0⟩:=actual_radius ha hz
  have A:0<a:=by linarith
  have Z:0<1-z:=sub_pos.mpr hz.2
  have G:0<gap a z:=gap_pos ha hz
  have P:sqrt z^2=z:=sq_sqrt hz.1.le
  have Q:sqrt (gap a z)^2=gap a z:=sq_sqrt G.le
  have S:sqrt (1-z)^2=1-z:=sq_sqrt Z.le
  unfold measuredLength
  rw [R,F0]
  have E:radiusD a z^2/(a^2/(1-z)*gap a z)+a^2/(1-z)*slope a z^2=lengthDensity a z^2:=by
    unfold radiusD slope lengthDensity
    simp only [div_pow,mul_pow,P,Q,S]
    field_simp [A.ne',Z.ne',G.ne',hz.1.ne'] <;>ring
  rw [E,sqrt_sq (by unfold lengthDensity;positivity [Z,hz.1,G])]
theorem killing_momentum {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):
    radius a z^2*slope a z/measuredLength a z (slope a z)=a:=by
  obtain ⟨_,R,_⟩:=actual_radius ha hz
  rw [actual_length ha hz,R]
  unfold lengthDensity slope
  have A:0<a:=by linarith
  field_simp [A.ne',hz.1.ne',sub_ne_zero.mpr hz.2.ne',
      (sqrt_pos.mpr hz.1).ne',(sqrt_pos.mpr (gap_pos ha hz)).ne'] <;>ring
theorem actual_velocity_variation {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):
    HasDerivAt (measuredLength a z) a (slope a z):=by
  have A:0<radius a z:=by linarith [(actual_radius ha hz).1]
  have B:0<F (radius a z):=AdS5CFT4.Gauge.NeutralScalar.F_positive (ha.trans (actual_radius ha hz).1)
  have K:0<radiusD a z^2/F (radius a z)+radius a z^2*slope a z^2:=by positivity [slope_pos ha hz]
  have H:=(((hasDerivAt_pow 2 (slope a z)).const_mul (radius a z^2)).const_add (radiusD a z^2/F (radius a z))).sqrt K.ne'
  apply H.congr_deriv
  have E:=killing_momentum ha hz
  unfold measuredLength at E
  norm_num
  field_simp [(sqrt_pos.mpr K).ne'] at E ⊢
  linear_combination E
#print axioms actual_radial_jet
#print axioms actual_length
#print axioms actual_velocity_variation
end AdS5CFT4.Gauge.HotPoint
