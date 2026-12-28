import AdS5CFT4.Moduli.ThermalCircleGeometry
/-! The true finite-cutoff Nambu–Goto density for either local circle
orientation, rationalized against the identical vacuum hemisphere.
The subtraction eliminates its z^-2 divergence before the thermal
parameter limit is taken. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalCircle
open Real Matrix Set
open scoped Matrix

def radicand (time:Bool)(m R z θ:ℝ):ℝ:=
  if time then f m z*z^2+(R^2-z^2)*(cos θ^2+sin θ^2/f m z)
  else z^2+(R^2-z^2)/f m z

def density (time:Bool)(m R z θ:ℝ):ℝ:=sqrt (radicand time m R z θ)/z^2
def vacuumDensity (R z:ℝ):ℝ:=R/z^2

def source (time:Bool)(m R z θ:ℝ):ℝ:=
  if time then (R^2-z^2)*sin θ^2/f m z-z^2
  else (R^2-z^2)/f m z

def corrected (time:Bool)(m R z θ:ℝ):ℝ:=
    z^2*source time m R z θ/(sqrt (radicand time m R z θ)+R)

theorem radicand_nonneg (time:Bool){m R z:ℝ}(zp:0≤z)(lt:z≤R)(fp:0<f m z)(θ:ℝ):
    0≤radicand time m R z θ:=by
  have p:0≤R^2-z^2:=by nlinarith
  cases time <;>simp [radicand] <;>positivity

theorem actual_circle_density (time:Bool){L m R z:ℝ}(Lp:0<L)(zp:0<z)(lt:z<R)(fp:0<f m z)(θ:ℝ):
    sqrt (gram L m z time (sphereRadius R z) (deriv (sphereRadius R) z) θ).det=L^2*density time m R z θ:=by
  have p:0<R^2-z^2:=by nlinarith
  have r:0<sphereRadius R z:=sqrt_pos.2 p
  have rs:sphereRadius R z^2=R^2-z^2:=sq_sqrt p.le
  have S:0≤radicand time m R z θ:=radicand_nonneg time zp.le lt.le fp θ
  rw [(sphere_radius_jet zp lt).deriv]
  have E: (gram L m z time (sphereRadius R z) (-z/sphereRadius R z) θ).det=
      L^4/z^4*radicand time m R z θ:=by
    cases time
    · rw [det_space]
      simp [radicand,←rs]
      field_simp [zp.ne',r.ne',fp.ne'] <;>ring
    · rw [det_time _ _ _ _ _ _ fp]
      simp [radicand,←rs]
      field_simp [zp.ne',r.ne',fp.ne'] <;>ring
  rw [E,density]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow,div_pow,sq_sqrt S]
  ring

theorem zero_radicand (time:Bool)(R z θ:ℝ):radicand time 0 R z θ=R^2:=by
  cases time <;>simp [radicand,f]


theorem exact_correction (time:Bool){m R z:ℝ}(zp:0<z)(lt:z≤R)(fp:0<f m z)(θ:ℝ):
    density time m R z θ-vacuumDensity R z=m*corrected time m R z θ:=by
  have Rpos:=zp.trans_le lt
  have J:radicand time m R z θ-R^2=m*z^4*source time m R z θ:=by
    cases time
    · simp [radicand,source]
      field_simp [fp.ne']
      unfold f
      ring
    · simp [radicand,source]
      have E:cos θ^2=1-sin θ^2:=by linarith [sin_sq_add_cos_sq θ]
      rw [E]
      field_simp [fp.ne']
      unfold f
      ring
  let s:=sqrt (radicand time m R z θ)
  have S:0≤radicand time m R z θ:=radicand_nonneg time zp.le lt fp θ
  have H:s^2=radicand time m R z θ:=sq_sqrt S
  have D:0<s+R:=add_pos_of_nonneg_of_pos (sqrt_nonneg _) Rpos
  have E:s-R=m*z^4*source time m R z θ/(s+R):=by
    apply (eq_div_iff D.ne').mpr
    nlinarith only [H,J]
  unfold density vacuumDensity corrected
  change s/z^2-R/z^2=m*(z^2*source time m R z θ/(s+R))
  rw [←sub_div,E]
  field_simp [zp.ne',D.ne'] <;>ring

theorem zero_corrected_space {R:ℝ}(Rp:0<R)(z θ:ℝ):
    corrected false 0 R z θ=z^2*(R^2-z^2)/(2*R):=by
  simp [corrected,source,f,zero_radicand,sqrt_sq Rp.le]
  ring

theorem zero_corrected_time {R:ℝ}(Rp:0<R)(z θ:ℝ):
    corrected true 0 R z θ=z^2*((R^2-z^2)*sin θ^2-z^2)/(2*R):=by
  simp [corrected,source,f,zero_radicand,sqrt_sq Rp.le]
  ring

theorem small_f {m R z:ℝ}(Rp:0<R)(mp:0≤m)(small:m*R^4≤1/2)(hz:z∈Icc 0 R):
    1/2≤f m z:=by
  have H:=pow_le_pow_left₀ hz.1 hz.2 4
  unfold f
  linarith [mul_le_mul_of_nonneg_left H mp]

theorem corrected_bound (time:Bool){m R z:ℝ}(Rp:0<R)(mp:0≤m)(small:m*R^4≤1/2)(hz:z∈Icc 0 R)(θ:ℝ):
    |corrected time m R z θ|≤3*R^3:=by
  have P:=small_f Rp mp small hz
  have fp:0<f m z:=lt_of_lt_of_le (by norm_num) P
  have Z:0≤R^2-z^2:=by nlinarith [hz.1,hz.2]
  have A:0≤sin θ^2:=sq_nonneg _
  have B:sin θ^2≤1:=by nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
  have q:0≤(R^2-z^2)*sin θ^2/f m z:=by positivity
  have q':(R^2-z^2)*sin θ^2/f m z≤2*R^2:=by
    apply (div_le_iff₀ fp).mpr
    have H: (R^2-z^2)*sin θ^2≤R^2:=by
      nlinarith [mul_le_mul_of_nonneg_left B Z]
    nlinarith [mul_le_mul_of_nonneg_left P (show 0≤2*R^2 by positivity)]
  have S:|source time m R z θ|≤3*R^2:=by
    cases time
    · simp [source,abs_of_nonneg (div_nonneg Z fp.le)]
      apply (div_le_iff₀ fp).mpr
      nlinarith [mul_le_mul_of_nonneg_left P (show 0≤3*R^2 by positivity)]
    · simp [source]
      apply abs_le.mpr
      constructor <;>nlinarith
  have D:0<sqrt (radicand time m R z θ)+R:=by positivity
  unfold corrected
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg z),abs_of_pos D]
  apply (div_le_iff₀ D).mpr
  have H:z^2≤R^2:=by nlinarith [hz.1,hz.2]
  have U:=mul_le_mul H S (abs_nonneg _) (sq_nonneg R)
  calc
    _≤R^2*(3*R^2):=U
    _≤3*R^3*(sqrt (radicand time m R z θ)+R):=by
      nlinarith [mul_nonneg (show 0≤3*R^3 by positivity) (sqrt_nonneg (radicand time m R z θ))]

#print axioms actual_circle_density
#print axioms exact_correction
#print axioms corrected_bound
end AdS5CFT4.Moduli.ThermalCircle
