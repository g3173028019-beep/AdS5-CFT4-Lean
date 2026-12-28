import AdS5CFT4.Moduli.D3BallRT
import AdS5CFT4.Moduli.D3BlackEinstein
/-! Genuine polar parametrization of a 3-dimensional spatial HRT
ball in AdS5 Schwarzschild. Let t∈(0,1), z=R e^w t,
r=R e^w √(1−t²), and dimensionless m=μ R⁴. Both actual tangent
jets are taken from this embedding. The sphere has the checked S²
angular area 4π, and the 4d boundary has three spatial directions.
The 4/3 disk area and metric exponents are not reused. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Matrix MeasureTheory Set Filter
open scoped Topology
def ang (t:ℝ):ℝ:=sqrt (1-t^2)
def radius (R:ℝ) (w:ℝ→ℝ) (t:ℝ):ℝ:=R*exp (w t)
def radialCoord (R:ℝ) (w:ℝ→ℝ) (t:ℝ):ℝ:=radius R w t*ang t
def depthCoord (R:ℝ) (w:ℝ→ℝ) (t:ℝ):ℝ:=radius R w t*t
def angularWeight (t:ℝ):ℝ:=ang t/t^3
theorem ang_pos {t:ℝ} (h: t∈Ioo (0:ℝ) 1):0<ang t:=by
  have q:t^2<(1:ℝ)^2:=(sq_lt_sq₀ h.1.le zero_le_one).mpr h.2
  exact sqrt_pos.mpr (sub_pos.mpr (by simpa only [one_pow] using q))
theorem ang_sq {t:ℝ} (h:t∈Ioo (0:ℝ) 1):ang t^2=1-t^2:=sq_sqrt (sqrt_pos.mp (ang_pos h)).le
theorem ang_jet {t:ℝ} (h:t∈Ioo (0:ℝ) 1):HasDerivAt ang (-t/ang t) t:=by
  unfold ang
  apply (((hasDerivAt_pow 2 t).const_sub 1).sqrt (sqrt_pos.mp (ang_pos h)).ne').congr_deriv
  ring
theorem radial_jet {R:ℝ} {w:ℝ→ℝ} {t e:ℝ} (h:t∈Ioo (0:ℝ) 1) (D:HasDerivAt w e t):
    HasDerivAt (radialCoord R w) (radius R w t*(e*ang t-t/ang t)) t:=by
  apply ((D.exp.const_mul R).fun_mul (ang_jet h)).congr_deriv
  unfold radius;ring
theorem depth_jet {R:ℝ} {w:ℝ→ℝ} {t e:ℝ} (D:HasDerivAt w e t):
    HasDerivAt (depthCoord R w) (radius R w t*(1+t*e)) t:=by
  apply ((D.exp.const_mul R).fun_mul (hasDerivAt_id' t)).congr_deriv
  unfold radius;ring
def massLoad (m t w:ℝ):ℝ:=m*exp (4*w)*t^4
def polarG (m t w e:ℝ):ℝ:=
  1+(1-t^2)*e^2+(1-t^2)*(1+t*e)^2*(massLoad m t w/(1-massLoad m t w))
def polarDensity (m t w e:ℝ):ℝ:=angularWeight t*sqrt (polarG m t w e)
def inducedGram (L μ r z rd zd:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  Matrix.diagonal ![(L^2/z^2)*(rd^2+zd^2/(1-μ*z^4)),L^2/z^2*r^2,L^2/z^2*r^2]
theorem physical_spatial_pullback {L z:ℝ} (lp:0<L) (zp:0<z) (H dx dz:ℝ)
    (F:0<1-(H^4/L^8)*z^4):
    (L^2/z)^2/L^2*dx^2+((-L^2/z^2)*dz)^2/AdS5CFT4.Moduli.Black.lapse L H (L^2/z)=
      L^2/z^2*(dx^2+dz^2/(1-H^4/L^8*z^4)):=by
  have A:AdS5CFT4.Moduli.Black.lapse L H (L^2/z)=(L^2/z^2)*(1-H^4/L^8*z^4):=by
    unfold AdS5CFT4.Moduli.Black.lapse
    field_simp [lp.ne',zp.ne'] <;>ring
  rw [A]
  field_simp [lp.ne',zp.ne',F.ne'] <;>ring
theorem gram_density {L r z μ:ℝ} (lp:0<L) (zp:0<z) (F:0<1-μ*z^4) (rd zd:ℝ):
    sqrt (inducedGram L μ r z rd zd).det=L^3*r^2/z^3*sqrt (rd^2+zd^2/(1-μ*z^4)):=by
  rw [inducedGram,Matrix.det_diagonal,Fin.prod_univ_three]
  change sqrt ((L^2/z^2*(rd^2+zd^2/(1-μ*z^4)))*(L^2/z^2*r^2)*(L^2/z^2*r^2))=_
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow,sq_sqrt (by positivity)]
  ring
theorem load_actual {R:ℝ} (hp:0<R) (m:ℝ) {w:ℝ→ℝ} (t:ℝ):
    (m/R^4)*(depthCoord R w t)^4=massLoad m t (w t):=by
  unfold depthCoord radius massLoad
  rw [show exp (4*w t)=(exp (w t))^4 by
    calc _=_:=by rw [←exp_natCast_mul];norm_num]
  field_simp [hp.ne'] <;>ring
theorem polarG_pos {m t w e:ℝ} (hm:0≤m) (ht:t∈Ioo (0:ℝ) 1) (F:massLoad m t w<1):
    0<polarG m t w e:=by
  have A:0≤1-t^2:=(sqrt_pos.mp (ang_pos ht)).le
  have B:0≤massLoad m t w:=by unfold massLoad;positivity
  unfold polarG
  positivity [sub_pos.mpr F]
theorem actual_polar_density {L R:ℝ} (lp:0<L) (hp:0<R) {m t e:ℝ} (hm:0≤m)
    {w:ℝ→ℝ} (ht:t∈Ioo (0:ℝ) 1) (D:HasDerivAt w e t) (F:massLoad m t (w t)<1):
    sqrt (inducedGram L (m/R^4) (radialCoord R w t) (depthCoord R w t)
      (deriv (radialCoord R w) t) (deriv (depthCoord R w) t)).det=
      L^3*polarDensity m t (w t) e:=by
  have zp:0<depthCoord R w t:=by unfold depthCoord radius;positivity [ht.1,exp_pos (w t)]
  have P:0<1-m/R^4*(depthCoord R w t)^4:=by rw [load_actual hp];exact sub_pos.mpr F
  rw [gram_density lp zp P,(radial_jet ht D).deriv,(depth_jet D).deriv,load_actual hp]
  let ρ:=radius R w t
  let a:=ang t
  let b:=massLoad m t (w t)
  have ρp:0<ρ:=by unfold ρ radius;positivity
  have ap:0<a:=ang_pos ht
  have a2:a^2=1-t^2:=ang_sq ht
  have bp:0<1-b:=sub_pos.mpr F
  have gp:0<polarG m t (w t) e:=polarG_pos hm ht F
  have E:(ρ*(e*a-t/a))^2+(ρ*(1+t*e))^2/(1-b)=ρ^2/a^2*polarG m t (w t) e:=by
    unfold polarG
    change _=ρ^2/a^2*(1+(1-t^2)*e^2+(1-t^2)*(1+t*e)^2*(b/(1-b)))
    rw [←a2]
    field_simp [ap.ne',bp.ne']
    ring_nf
    have T:t^2=1-a^2:=by linarith
    rw [T]
    ring
  change L^3*(ρ*a)^2/(ρ*t)^3*sqrt ((ρ*(e*a-t/a))^2+(ρ*(1+t*e))^2/(1-b))=
    L^3*polarDensity m t (w t) e
  rw [E,sqrt_mul (by positivity :0≤ρ^2/a^2),←div_pow,sqrt_sq (by positivity)]
  unfold polarDensity angularWeight
  change L^3*(ρ*a)^2/(ρ*t)^3*(ρ/a*sqrt (polarG m t (w t) e))=
    L^3*(a/t^3*sqrt (polarG m t (w t) e))
  field_simp [ρp.ne',ap.ne',ht.1.ne'] <;>ring
#print axioms physical_spatial_pullback
#print axioms actual_polar_density
end AdS5CFT4.Gauge.ThermalBall
