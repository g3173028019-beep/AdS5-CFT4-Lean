import AdS5CFT4.Moduli.RGDiskBoundary
/-! Exact radial disk Green integral and ellipsoid form. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk
open Real Set MeasureTheory
open scoped Topology Interval
def diskGreen(a u w:ℝ):ℝ:=(1/(π*a^2))*(∫s in (0:ℝ)..a,∫t in -π..π,raw u w s t)
theorem boundary_rewrite {a w:ℝ}(wp:0<w)(u t:ℝ):
    radialFlux u w a t=(1/2)*(1+(a^2-u^2-w^2)/den (a^2+u^2+w^2) (2*a*u) t):=by
  have e:D u w a t=den (a^2+u^2+w^2) (2*a*u) t:=rfl
  unfold radialFlux;rw [←e];field_simp [(D_pos wp u a t).ne'];unfold D;ring
theorem exact_disk_green {a u w:ℝ}(ap:0<a)(up:0≤u)(wp:0<w):
    diskGreen a u w=(1+(a^2-u^2-w^2)/sqrt ((a^2+u^2+w^2)^2-4*a^2*u^2))/(2*a^2*w^2):=by
  let A:=a^2+u^2+w^2
  let B:=2*a*u
  have bp:0≤B:=by unfold B;positivity
  have ab:B<A:=by dsimp [A,B];nlinarith [sq_nonneg (a-u),sq_pos_of_pos wp]
  have d:Continuous (den A B):=by unfold den;fun_prop
  have c:Continuous (fun t=>1/den A B t):=continuous_const.div d (fun t=>(den_pos bp ab t).ne')
  have eq:=disk_boundary ap wp u
  simp_rw [boundary_rewrite wp u] at eq
  have se:∀t:ℝ,(1/2)*(1+(a^2-u^2-w^2)/den A B t)=(1/2)*(1+(a^2-u^2-w^2)*(1/den A B t)):=by intro t;ring
  change 2*w^2*(∫s in (0:ℝ)..a,∫t in -π..π,raw u w s t)=∫t in -π..π,(1/2)*(1+(a^2-u^2-w^2)/den A B t) at eq
  simp_rw [se] at eq
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const ((c.const_mul (a^2-u^2-w^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,angular_resolvent bp ab] at eq
  simp only [smul_eq_mul,mul_one] at eq
  unfold diskGreen;dsimp [A,B] at eq
  have sq:((2*a*u)^2)=4*a^2*u^2:=by ring
  rw [sq] at eq
  generalize sqrt ((a^2+u^2+w^2)^2-4*a^2*u^2)=S at eq ⊢
  field_simp [ap.ne',wp.ne',pi_ne_zero]
  linear_combination eq
theorem ellipsoid_green {a r t:ℝ}(ap:0<a)(rp:0<r)(sp:0≤sin t)(cp:0<cos t):
    diskGreen a (sqrt (r^2+a^2)*sin t) (r*cos t)=1/(r^2*(r^2+a^2*cos t^2)):=by
  have wp:0<r*cos t:=mul_pos rp cp
  rw [exact_disk_green ap (by positivity) wp]
  rw [mul_pow,mul_pow,sq_sqrt (by positivity : 0≤r^2+a^2)]
  have sc:=cos_sq_add_sin_sq t
  have e:(a^2+(r^2+a^2)*sin t^2+r^2*cos t^2)^2-4*a^2*((r^2+a^2)*sin t^2)=(r^2+a^2*cos t^2)^2:=by
    rw [show sin t^2=1-cos t^2 by linarith];ring
  rw [e,sqrt_sq (by positivity)]
  rw [show sin t^2=1-cos t^2 by linarith]
  field_simp [ap.ne',rp.ne',cp.ne',show r^2+a^2*cos t^2≠0 by positivity] <;>ring
#print axioms actual_divergence
#print axioms disk_boundary
#print axioms exact_disk_green
#print axioms ellipsoid_green
end AdS5CFT4.Moduli.RGWall.Disk
