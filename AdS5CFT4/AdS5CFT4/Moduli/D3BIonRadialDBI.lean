import AdS5CFT4.Moduli.D3BornInfeldGeometry
import AdS5CFT4.Moduli.D3ProbeQuartic
/-! Dyonic D3 BIon, static radial scalar embedding with parallel
electric/magnetic fields in a source D3 background. The scalar slope
p and two field entries e,b are in coordinate radial orthonormal
spherical frames before the warp factors. C4 WZ subtracts T₃/h as in
the calibrated D3 probe; an axion shift is dealt with separately.
The harmonic warp may vary with the scalar position; this is local. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon
open Real Matrix

def radialMatrix(h p b e:ℝ):Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ:=
  let a:=(sqrt h)⁻¹
  Matrix.fromBlocks !![-a,e;-e,a+sqrt h*p^2] 0 0 !![a,b;-b,a]
def spatial(h p:ℝ):ℝ:=1+h*p^2
def magnetic(h b:ℝ):ℝ:=1+h*b^2
def electricRad(h p e:ℝ):ℝ:=spatial h p-h*e^2
def total(h b d:ℝ):ℝ:=1+h*(b^2+d^2)
def lag(T h p b e:ℝ):ℝ:=T*(h⁻¹-sqrt (-(radialMatrix h p b e).det))
theorem actual_radial_det {h:ℝ}(hp:0<h)(p b e:ℝ):
    -(radialMatrix h p b e).det=electricRad h p e*magnetic h b/h^2:=by
  have s:=sqrt_pos.mpr hp
  have e2:=sq_sqrt hp.le
  unfold radialMatrix electricRad spatial magnetic
  rw [det_fromBlocks_zero₂₁,det_fin_two_of,det_fin_two_of]
  rw [←e2,sqrt_sq s.le]
  field_simp [s.ne']
  ring
theorem magnetic_pos {h:ℝ}(hp:0<h)(b:ℝ):0<magnetic h b:=by unfold magnetic;positivity
theorem spatial_pos {h:ℝ}(hp:0<h)(p:ℝ):0<spatial h p:=by unfold spatial;positivity
theorem total_pos {h:ℝ}(hp:0<h)(b d:ℝ):0<total h b d:=by unfold total;positivity
theorem actual_lag {h p e:ℝ}(hp:0<h)(ep:0<electricRad h p e)(T b:ℝ):
    lag T h p b e=T/h*(1-sqrt (electricRad h p e)*sqrt (magnetic h b)):=by
  unfold lag
  rw [actual_radial_det hp,sqrt_div' _ (sq_nonneg h),sqrt_mul ep.le,sqrt_sq hp.le]
  ring

def displacement(h p b e:ℝ):ℝ:=e*sqrt (magnetic h b)/sqrt (electricRad h p e)
def electricFrom(h p b d:ℝ):ℝ:=d*sqrt (spatial h p)/sqrt (total h b d)
theorem actual_radial_momentum {h p b e:ℝ}(hp:0<h)(ep:0<electricRad h p e)(T:ℝ):
    HasDerivAt (lag T h p b) (T*displacement h p b e) e:=by
  have d:HasDerivAt (electricRad h p) (-2*h*e) e:=by
    have H:=(((hasDerivAt_pow 2 e).const_mul h).const_sub (spatial h p))
    convert H using 1
    · rfl
    · ring
  have j:=((((d.sqrt ep.ne').mul_const (sqrt (magnetic h b))).const_sub 1).const_mul (T/h))
  have eq:lag T h p b=ᶠ[nhds e] fun r=>T/h*(1-sqrt (electricRad h p r)*sqrt (magnetic h b)):=by
    have c:Continuous (electricRad h p):=by unfold electricRad;fun_prop
    filter_upwards [c.continuousAt (x:=e).tendsto.eventually (lt_mem_nhds ep)] with r hr
    exact actual_lag hp hr T b
  apply (j.congr_of_eventuallyEq eq).congr_deriv
  unfold displacement
  field_simp [hp.ne',(sqrt_pos.mpr ep).ne']

theorem real_inverse_radicand {h:ℝ}(hp:0<h)(p b d:ℝ):
    electricRad h p (electricFrom h p b d)=spatial h p*magnetic h b/total h b d:=by
  unfold electricRad electricFrom
  rw [div_pow,mul_pow,sq_sqrt (spatial_pos hp p).le,sq_sqrt (total_pos hp b d).le]
  unfold spatial magnetic total
  field_simp [(total_pos hp b d).ne']
  ring
theorem physical_inverse_radicand {h:ℝ}(hp:0<h)(p b d:ℝ):
    0<electricRad h p (electricFrom h p b d):=by
  rw [real_inverse_radicand hp]
  exact div_pos (mul_pos (spatial_pos hp _) (magnetic_pos hp _)) (total_pos hp _ _)
theorem inverse_root {h:ℝ}(hp:0<h)(p b d:ℝ):
    sqrt (electricRad h p (electricFrom h p b d))=
      sqrt (spatial h p)*sqrt (magnetic h b)/sqrt (total h b d):=by
  rw [real_inverse_radicand hp,sqrt_div (mul_nonneg (spatial_pos hp p).le (magnetic_pos hp b).le),
    sqrt_mul (spatial_pos hp p).le]
theorem actual_inverse {h:ℝ}(hp:0<h)(p b d:ℝ):
    displacement h p b (electricFrom h p b d)=d:=by
  unfold displacement
  rw [inverse_root hp]
  unfold electricFrom
  field_simp [(sqrt_pos.mpr (spatial_pos hp p)).ne',(sqrt_pos.mpr (magnetic_pos hp b)).ne',
    (sqrt_pos.mpr (total_pos hp b d)).ne']
def energy(T h p b d:ℝ):ℝ:=T/h*(sqrt (spatial h p)*sqrt (total h b d)-1)
theorem actual_fixed_flux_energy {h:ℝ}(hp:0<h)(T p b d:ℝ):
    T*d*electricFrom h p b d-lag T h p b (electricFrom h p b d)=energy T h p b d:=by
  rw [actual_lag hp (physical_inverse_radicand hp p b d),inverse_root hp]
  unfold electricFrom energy
  let v:=sqrt (total h b d)
  let u:=sqrt (spatial h p)
  let w:=sqrt (magnetic h b)
  have vp:0<v:=sqrt_pos.mpr (total_pos hp b d)
  have v2:v^2=total h b d:=sq_sqrt (total_pos hp b d).le
  have w2:w^2=magnetic h b:=sq_sqrt (magnetic_pos hp b).le
  change T*d*(d*u/v)-T/h*(1-u*w/v*w)=T/h*(u*v-1)
  field_simp [hp.ne',vp.ne']
  unfold total at v2
  unfold magnetic at w2
  linear_combination T*u*(w2-v2)
#print axioms actual_radial_det
#print axioms actual_radial_momentum
#print axioms actual_inverse
#print axioms actual_fixed_flux_energy
end AdS5CFT4.Moduli.D3BIon
