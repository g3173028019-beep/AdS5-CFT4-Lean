import AdS5CFT4.Gauge.VaidyaKGAction
/-! Original local Euler equation for the Vaidya Fourier pair.
Actual partial derivatives a=Φ_v, b=Φ_r and commuting mixed
jet c give the neutral characteristic equation. In EF gauge
the changing mass appears only in the radial row: there is
literally no m'(v) in the time derivative of the original
canonical radial momentum. This is the decisive thin-null-shell
matching structure. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Set MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Gauge.Vaidya (f fr fv f_r f_v)
def spatialRow (L m r k M2 value b d:ℝ):ℝ:=
  weight L r*(f L m r*d+fr L m r*b-massTerm L r k M2*value)+weightD L r*f L m r*b
def waveRow (L m r k M2 value a b c d:ℝ):ℝ:=
  2*weight L r*c+weightD L r*a+spatialRow L m r k M2 value b d
def rawEL (L k M2:ℝ)(m:ℝ→ℝ)(φ a b:ℝ→ℝ→ℝ)(v r:ℝ):ℝ:=
  deriv (fun t=>momentumV L r (b t r)) v+
    deriv (fun u=>momentumR L (m v) u (a v u) (b v u)) r-
    force L r k M2 (φ v r)
theorem currentV_jet {L r v c:ℝ}{b:ℝ→ℝ}(D:HasDerivAt b c v):
    HasDerivAt (fun t=>momentumV L r (b t)) (-weight L r*c) v:=by
  exact D.const_mul (-weight L r)
theorem currentR_jet {L m r c d:ℝ}{a b:ℝ→ℝ}(rp:0<r)
    (A:HasDerivAt a c r)(B:HasDerivAt b d r):
    HasDerivAt (fun u=>momentumR L m u (a u) (b u))
      (-weightD L r*(a r+f L m r*b r)-weight L r*(c+fr L m r*b r+f L m r*d)) r:=by
  unfold momentumR
  have J:=((f_r L m rp).fun_mul B)
  have X:=((weight_jet L r).neg.fun_mul (A.fun_add J))
  apply X.congr_deriv
  simp only [Pi.neg_apply]
  ring
theorem actual_EL {L k M2 v r c d:ℝ}(rp:0<r)(m:ℝ→ℝ)(φ a b:ℝ→ℝ→ℝ)
    (Dvr:HasDerivAt (fun t=>b t r) c v)
    (Drv:HasDerivAt (a v) c r)
    (Drr:HasDerivAt (b v) d r):
    rawEL L k M2 m φ a b v r= -waveRow L (m v) r k M2 (φ v r) (a v r) (b v r) c d:=by
  unfold rawEL waveRow spatialRow force
  rw [(currentV_jet Dvr).deriv,(currentR_jet rp Drv Drr).deriv]
  ring
theorem physical_wave {L k M2 v r c d:ℝ}(rp:0<r)(m:ℝ→ℝ)(φ a b:ℝ→ℝ→ℝ)
    (Dvr:HasDerivAt (fun t=>b t r) c v)
    (Drv:HasDerivAt (a v) c r)
    (Drr:HasDerivAt (b v) d r):
    rawEL L k M2 m φ a b v r=0↔waveRow L (m v) r k M2 (φ v r) (a v r) (b v r) c d=0:=by
  rw [actual_EL rp m φ a b Dvr Drv Drr,neg_eq_zero]
theorem true_time_flux {L r v a c:ℝ}{φ b:ℝ→ℝ}(A:HasDerivAt φ a v)(B:HasDerivAt b c v):
    HasDerivAt (fun t=>2*weight L r*b t+weightD L r*φ t)
      (2*weight L r*c+weightD L r*a) v:=
  ((B.const_mul (2*weight L r)).fun_add (A.const_mul (weightD L r)))
#print axioms actual_EL
#print axioms physical_wave
#print axioms true_time_flux
end AdS5CFT4.Gauge.VaidyaKG
