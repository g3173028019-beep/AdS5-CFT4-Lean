import AdS5CFT4.Gauge.STUOpticalAllMetric
import AdS5CFT4.Gauge.STUOpticalAllRawRead
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology
def optArealA{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(r:ℝ):CVec:=m.a (h/r)
def optArealDA{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(r:ℝ)(i:Fin 3):ℂ:=(-h/r^2:ℝ) • m.da (h/r) i
theorem opt_areal_Ajet{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(hp:0<h){r:ℝ}(hr:h<r)(i:Fin 3):
    HasDerivAt (fun r=>optArealA m r i) (optArealDA m r i) r:=(m.aj (h/r) ⟨div_pos hp (hp.trans hr),(div_lt_one (hp.trans hr)).mpr hr⟩ i).scomp r (radial_jet h (hp.trans hr).ne')
def optFullCurrent{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(a:ℝ→CVec)(u:ℝ)(i:Fin 3):ℂ:=
    -efMomentum Q h s m.a m.da u i+(STUIncoherent.density Q (horizonM Q h) (h/u) i:ℂ)*optShift Q h a u
theorem opt_full_current_areal{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(a:ℝ→CVec)(hp:0<h)(qp:∀i,0≤Q i){u:ℝ}(hu:u∈exterior)(i:Fin 3):
    optFullCurrent m a u i=arealMomentum Q h s (optArealA m) (optArealDA m) (h/u) i+
      (STUIncoherent.density Q (horizonM Q h) (h/u) i:ℂ)*optArealShift Q h a (h/u):=by
  unfold optFullCurrent arealMomentum optArealA optArealDA optArealShift efMomentum
  rw [show h/(h/u)=u by field_simp [hp.ne',hu.1.ne'],←actual_kinetic hp hu.1 qp i,←actual_alpha hp hu.1 qp i]
  simp only [Complex.real_smul]
  push_cast
  field_simp [ofReal_ne_zero.mpr hp.ne',ofReal_ne_zero.mpr hu.1.ne'] <;>ring
theorem actual_optical_current_finite{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (D:OpticalUVData (canonical (ingoingEF U hp qp temp) hp qp temp))(i:Fin 3):
    let m:=ingoingEF U hp qp temp
    let a:=closedIntervalField D.src c m.a
    Tendsto (fun u=>optFullCurrent m a u i+Real.log u • (s^2*D.src i)) (𝓝[>] (0:ℝ)) (𝓝 (-D.resp i)):=by
  dsimp only
  let m:=ingoingEF U hp qp temp
  let a:=closedIntervalField D.src c m.a
  have C:Continuous a:=actual_optical_closed_field U hp qp temp D
  have S:Tendsto (optShift Q h a) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [opt_shift_zero] using ((opt_shift_cont hp qp C).continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have J:Tendsto (fun u=>(STUIncoherent.density Q (horizonM Q h) (h/u) i:ℂ)*optShift Q h a u) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have L:=S.const_mul ((2*sqrt (horizonM Q h)*sqrt (Q i):ℝ):ℂ)
    simp only [mul_zero] at L
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with u (hu:0<u)
    rw [(STUIncoherent.physical_coefficients (horizonM_pos hp qp) (div_pos hp hu) qp i).1]
  have R:=(optical_actual_ef_finite m hp qp temp D i).neg.add J
  simp only [add_zero] at R
  apply R.congr
  intro u
  change -(efMomentum Q h s m.a m.da u i-Real.log u • (s^2*D.src i))+
    (STUIncoherent.density Q (horizonM Q h) (h/u) i:ℂ)*optShift Q h a u=optFullCurrent m a u i+Real.log u • (s^2*D.src i)
  unfold optFullCurrent;abel
#print axioms opt_areal_Ajet
#print axioms opt_full_current_areal
#print axioms actual_optical_current_finite
end AdS5CFT4.Gauge.STUOpticalAll
