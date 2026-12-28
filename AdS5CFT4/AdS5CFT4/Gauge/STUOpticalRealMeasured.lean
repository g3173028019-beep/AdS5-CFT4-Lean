import AdS5CFT4.Gauge.STUOpticalRealBoundary
import AdS5CFT4.Gauge.STUOpticalRealSpectral
import AdS5CFT4.Gauge.STUOpticalAllCurrent
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology BigOperators ComplexConjugate
theorem actual_opt_shift_constraint_nonzero{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(sn:s≠0)
    (D:OpticalUVData (canonical (ingoingEF U hp qp temp) hp qp temp)):
    let m:=ingoingEF U hp qp temp
    let a:=closedIntervalField D.src c m.a
    ∀r>h,∃dv:ℂ,HasDerivAt (optArealShift Q h a) dv r∧momentumConstraint Q (horizonM Q h) r s dv (m.a (h/r)):=by
  dsimp only
  let m:=ingoingEF U hp qp temp
  let a:=closedIntervalField D.src c m.a
  have C:Continuous a:=actual_optical_closed_field U hp qp temp D
  intro r hr
  have rp:0<r:=hp.trans hr
  have uu:h/r∈exterior:=⟨div_pos hp rp,(div_lt_one rp).mpr hr⟩
  have A0:a (h/r)=m.a (h/r):=closedInterval_inside D.src c m.a uu
  let d:ℂ:= -∑i:Fin 3,(STUIncoherent.coefficient Q (horizonM Q h) r i:ℂ)*m.a (h/r) i
  refine ⟨d,?_,?_⟩
  · have J:HasDerivAt (optArealShift Q h a) ((-h/r^2:ℝ) • optShiftD Q h a (h/r)) r:=
      (opt_shift_jet hp qp C (h/r)).scomp r (radial_jet h rp.ne')
    apply J.congr_deriv
    rw [opt_shiftD_coeff hp qp a uu.1,A0,show h/(h/r)=r by field_simp [hp.ne',rp.ne']]
    unfold d
    simp only [Complex.real_smul]
    push_cast;field_simp [ofReal_ne_zero.mpr rp.ne',ofReal_ne_zero.mpr hp.ne'] <;>ring
  · exact (actual_constraint_readout rp sn (m.a (h/r))).mpr rfl
theorem actual_retarded_real_absorption{Q:Charge}{h ω G:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(wn:ω≠0)(gp:0<G):
    ∃R:End CVec,Tendsto (actualOpticalResponse hp qp temp) (𝓝[{s:ℂ|0<s.re}] (STUOptical.freq ω)) (𝓝 R)∧
      ∀j:CVec,∃c:CVec,∃U:Ingoing Q h (STUOptical.freq ω) c,∃D:OpticalUVData (allCanonical U hp qp temp),
        D.src=j∧D.resp=R j∧-(∑i:Fin 3,conj (j i)*(R j) i).im/(16*Real.pi*G*ω)=optHorizonAbs Q h c/(16*Real.pi*G)∧
        0≤optHorizonAbs Q h c/(16*Real.pi*G)∧(j≠0→0<optHorizonAbs Q h c/(16*Real.pi*G)):=by
  obtain ⟨R,T,F⟩:=actual_optical_real_boundary hp qp temp wn
  refine ⟨R,T,?_⟩
  intro j
  obtain ⟨c,U,D,S,E,N⟩:=F j
  have A:=actual_real_absorption U hp qp temp wn gp D
  rw [S,E] at A
  exact ⟨c,U,D,S,E,A.1,A.2.1,fun hn=>A.2.2 (N hn)⟩
#print axioms actual_opt_shift_constraint_nonzero
#print axioms actual_retarded_real_absorption
end AdS5CFT4.Gauge.STUOpticalAll
