import AdS5CFT4.Moduli.D3BIonTransverseWave
/-! Actual inversion of the two ends of the physical BIon
s-wave equation. The string-length coordinate σ and reciprocal
D3-radius coordinate exchange under Kelvin, with the normalized
amplitude factor σ/√Q. Differentiate it genuinely twice; the
Wronskian changes orientation, not its magnitude. No assertion
of a complete scattering spectrum or Jost asymptotics. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.Transverse
open Real Filter Set
open scoped Topology

def kelvin(Q:ℝ)(f:ℝ→ℝ)(z:ℝ):ℝ:=z/sqrt Q*f (spikeCoord Q z)
def kelvinSlope(Q:ℝ)(f v:ℝ→ℝ)(z:ℝ):ℝ:=(f (spikeCoord Q z)-spikeCoord Q z*v (spikeCoord Q z))/sqrt Q

theorem kelvin_first_jet {Q z:ℝ}(qp:0<Q)(zp:0<z)(f v:ℝ→ℝ)
    (h:HasDerivAt f (v (spikeCoord Q z)) (spikeCoord Q z)):
    HasDerivAt (kelvin Q f) (kelvinSlope Q f v z) z:=by
  have H:=((hasDerivAt_id z).div_const (sqrt Q)).mul (actual_pullback_gradient qp zp h)
  apply H.congr_deriv
  unfold kelvinSlope spikeCoord
  simp only [id_eq]
  field_simp [zp.ne',(sqrt_pos.mpr qp).ne'] <;>ring

theorem actual_kelvin_second_jet {Q z:ℝ}(qp:0<Q)(zp:0<z)(f v w:ℝ→ℝ)
    (f1:∀s>0,HasDerivAt f (v s) s)(f2:∀s>0,HasDerivAt v (w s) s):
    HasDerivAt (deriv (kelvin Q f)) ((Q^2/(sqrt Q*z^3))*w (spikeCoord Q z)) z:=by
  have pos:0<spikeCoord Q z:=div_pos qp zp
  have G:=actual_pullback_gradient qp zp (f1 _ pos)
  have V:=actual_pullback_gradient qp zp (f2 _ pos)
  have C:=spike_coord_jet zp Q
  have D:HasDerivAt (kelvinSlope Q f v) ((Q^2/(sqrt Q*z^3))*w (spikeCoord Q z)) z:=by
    apply ((G.sub (C.mul V)).div_const (sqrt Q)).congr_deriv
    unfold spikeCoord
    field_simp [zp.ne',(sqrt_pos.mpr qp).ne'] <;>ring
  have J:deriv (kelvin Q f)=ᶠ[𝓝 z]kelvinSlope Q f v:=by
    filter_upwards [Ioi_mem_nhds zp] with s sp
    exact (kelvin_first_jet qp sp f v (f1 _ (div_pos qp sp))).deriv
  exact D.congr_of_eventuallyEq J

theorem kelvin_involution {Q z:ℝ}(qp:0<Q)(zp:0<z)(f:ℝ→ℝ):kelvin Q (kelvin Q f) z=f z:=by
  unfold kelvin
  rw [inverse_spike_coord qp zp]
  unfold spikeCoord
  have s:(sqrt Q)^2=Q:=sq_sqrt qp.le
  field_simp [(sqrt_pos.mpr qp).ne',zp.ne']
  linear_combination -(f z)*s

theorem actual_kelvin_wave {Q z:ℝ}(qp:0<Q)(zp:0<z)(ω:ℝ)(f v w:ℝ→ℝ)
    (f1:∀s>0,HasDerivAt f (v s) s)(f2:∀s>0,HasDerivAt v (w s) s):
    worldResidual Q ω (kelvin Q f) z=(Q^2/(sqrt Q*z^3))*worldResidual Q ω f (spikeCoord Q z):=by
  have pos:0<spikeCoord Q z:=div_pos qp zp
  have E:deriv f=ᶠ[𝓝 (spikeCoord Q z)]v:=by filter_upwards [Ioi_mem_nhds pos] with s hs;exact (f1 s hs).deriv
  have H:HasDerivAt (deriv f) (w (spikeCoord Q z)) (spikeCoord Q z):=(f2 _ pos).congr_of_eventuallyEq E
  unfold worldResidual
  rw [(actual_kelvin_second_jet qp zp f v w f1 f2).deriv,H.deriv]
  unfold kelvin spikeCoord
  field_simp [qp.ne',zp.ne',(sqrt_pos.mpr qp).ne'] <;>ring

theorem kelvin_zero_equiv {Q z:ℝ}(qp:0<Q)(zp:0<z)(ω:ℝ)(f v w:ℝ→ℝ)
    (f1:∀s>0,HasDerivAt f (v s) s)(f2:∀s>0,HasDerivAt v (w s) s):
    worldResidual Q ω (kelvin Q f) z=0↔worldResidual Q ω f (spikeCoord Q z)=0:=by
  rw [actual_kelvin_wave qp zp ω f v w f1 f2]
  exact mul_eq_zero.trans ⟨fun H=>H.resolve_left (by positivity),Or.inr⟩

def waveWronskian(f g:ℝ→ℝ)(z:ℝ):ℝ:=f z*deriv g z-deriv f z*g z

theorem kelvin_flux_orientation {Q z:ℝ}(qp:0<Q)(zp:0<z)(f g v w:ℝ→ℝ)
    (f1:∀s>0,HasDerivAt f (v s) s)(g1:∀s>0,HasDerivAt g (w s) s):
    waveWronskian (kelvin Q f) (kelvin Q g) z= -waveWronskian f g (spikeCoord Q z):=by
  have pos:0<spikeCoord Q z:=div_pos qp zp
  unfold waveWronskian
  rw [(kelvin_first_jet qp zp f v (f1 _ pos)).deriv,(kelvin_first_jet qp zp g w (g1 _ pos)).deriv,
    (f1 _ pos).deriv,(g1 _ pos).deriv]
  unfold kelvin kelvinSlope
  have ss:(sqrt Q)^2=Q:=sq_sqrt qp.le
  have T: z/(sqrt Q)*(spikeCoord Q z)/(sqrt Q)=1:=by
    unfold spikeCoord
    field_simp [zp.ne',(sqrt_pos.mpr qp).ne'];rw [ss]
  calc _= (z/sqrt Q*(spikeCoord Q z)/sqrt Q)* (v (spikeCoord Q z)*g (spikeCoord Q z)-f (spikeCoord Q z)*w (spikeCoord Q z)):=by ring
    _=_:=by rw [T,one_mul];ring

theorem wronskian_local_conservation {Q z:ℝ}(zp:0<z)(ω:ℝ)(f g v w a b:ℝ→ℝ)
    (f1:∀s>0,HasDerivAt f (v s) s)(g1:∀s>0,HasDerivAt g (w s) s)
    (f2:∀s>0,HasDerivAt v (a s) s)(g2:∀s>0,HasDerivAt w (b s) s)
    (F:worldResidual Q ω f z=0)(G:worldResidual Q ω g z=0):HasDerivAt (waveWronskian f g) 0 z:=by
  have Ef:deriv f=ᶠ[𝓝 z]v:=by filter_upwards [Ioi_mem_nhds zp] with s hs;exact (f1 s hs).deriv
  have Eg:deriv g=ᶠ[𝓝 z]w:=by filter_upwards [Ioi_mem_nhds zp] with s hs;exact (g1 s hs).deriv
  have ff:HasDerivAt (deriv f) (a z) z:=(f2 z zp).congr_of_eventuallyEq Ef
  have gg:HasDerivAt (deriv g) (b z) z:=(g2 z zp).congr_of_eventuallyEq Eg
  have J:=((f1 z zp).mul gg).sub (ff.mul (g1 z zp))
  apply J.congr_deriv
  rw [(f1 z zp).deriv,(g1 z zp).deriv]
  unfold worldResidual at F G
  rw [ff.deriv] at F
  rw [gg.deriv] at G
  linear_combination f z*G-g z*F
#print axioms actual_kelvin_second_jet
#print axioms actual_kelvin_wave
#print axioms kelvin_involution
#print axioms kelvin_flux_orientation
#print axioms wronskian_local_conservation
end AdS5CFT4.Moduli.D3BIon.Transverse
