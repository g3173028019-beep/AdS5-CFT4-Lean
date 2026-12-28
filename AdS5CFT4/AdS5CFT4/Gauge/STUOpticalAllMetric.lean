import AdS5CFT4.Gauge.STUOpticalAllClosed
import AdS5CFT4.Gauge.STURCurrentModeMetricReconstruction
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators
def optShiftWeight(Q:Charge)(h u:ℝ):ℝ:=2*sqrt (horizonM Q h)*u^3/(h^4*STUTensor.g Q h u)
def optShiftD(Q:Charge)(h:ℝ)(a:ℝ→CVec)(u:ℝ):ℂ:= (optShiftWeight Q h u:ℂ)*overlapC Q (a u)
def optShift(Q:Charge)(h:ℝ)(a:ℝ→CVec)(u:ℝ):ℂ:=∫t in 0..u,optShiftD Q h a t
theorem opt_shiftD_cont{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i){a:ℝ→CVec}(C:Continuous a):Continuous (optShiftD Q h a):=by
  have G:Continuous (STUTensor.g Q h):=by unfold STUTensor.g;fun_prop
  have W:Continuous (optShiftWeight Q h):=by
    unfold optShiftWeight
    have A:Continuous (fun u:ℝ=>2*sqrt (horizonM Q h)*u^3):=by fun_prop
    have B:Continuous (fun u:ℝ=>h^4*STUTensor.g Q h u):=continuous_const.mul G
    exact A.div B (fun u=>mul_ne_zero (pow_ne_zero 4 hp.ne') (STUTensor.g_pos qp h u).ne')
  unfold optShiftD overlapC
  apply (continuous_ofReal.comp W).mul
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_apply i).comp C)
theorem opt_shift_jet{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i){a:ℝ→CVec}(C:Continuous a)(u:ℝ):
    HasDerivAt (optShift Q h a) (optShiftD Q h a u) u:=by
  have F:=opt_shiftD_cont hp qp C
  exact intervalIntegral.integral_hasDerivAt_right (F.intervalIntegrable _ _) (F.stronglyMeasurableAtFilter ..) F.continuousAt
theorem opt_shift_cont{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i){a:ℝ→CVec}(C:Continuous a):Continuous (optShift Q h a):=
  continuous_iff_continuousAt.mpr (fun u=>(opt_shift_jet hp qp C u).continuousAt)
theorem opt_shift_zero(Q:Charge)(h:ℝ)(a:ℝ→CVec):optShift Q h a 0=0:=by simp [optShift]
theorem opt_shiftD_coeff{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(a:ℝ→CVec){u:ℝ}(hu:0<u):
    optShiftD Q h a u=(h/u^2:ℝ)*∑i:Fin 3,(STUIncoherent.coefficient Q (horizonM Q h) (h/u) i:ℂ)*a u i:=by
  have r:0<h/u:=div_pos hp hu
  have M:=horizonM_pos hp qp
  have G0:AdS5CFT4.Moduli.STU.P Q (h/u)=(h/u)^6*STUTensor.g Q h u:=by
    unfold STUTensor.g AdS5CFT4.Moduli.STU.P B STUTensor.a
    field_simp [hp.ne',hu.ne'] <;>ring
  have CC (i:Fin 3):STUIncoherent.coefficient Q (horizonM Q h) (h/u) i=
      2*(h/u)*sqrt (horizonM Q h)*sqrt (Q i)/AdS5CFT4.Moduli.STU.P Q (h/u):=(STUIncoherent.physical_coefficients M r qp i).2.1
  unfold optShiftD overlapC optShiftWeight
  simp_rw [CC,G0]
  simp only [Fin.sum_univ_three]
  push_cast
  field_simp [ofReal_ne_zero.mpr hp.ne',ofReal_ne_zero.mpr hu.ne',ofReal_ne_zero.mpr (STUTensor.g_pos qp h u).ne'] <;>ring
def optArealShift(Q:Charge)(h:ℝ)(a:ℝ→CVec)(r:ℝ):ℂ:=optShift Q h a (h/r)
theorem actual_opt_shift_constraint{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(U:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re)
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
  · have sn:s≠0:=by intro e;rw [e,Complex.zero_re] at hs;exact (lt_irrefl _ hs)
    exact (actual_constraint_readout rp sn (m.a (h/r))).mpr rfl
theorem actual_opt_shift_endpoints{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i){a:ℝ→CVec}(C:Continuous a):
    Tendsto (optArealShift Q h a) atTop (𝓝 0)∧
    Tendsto (optArealShift Q h a) (𝓝[>] h) (𝓝 (optShift Q h a 1)):=by
  have F:=opt_shift_cont hp qp C
  have R:Tendsto (fun r:ℝ=>h/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have U:=((F.continuousAt (x:=(0:ℝ))).tendsto.comp R)
  have H:ContinuousAt (fun r:ℝ=>h/r) h:=continuousAt_const.div continuousAt_id hp.ne'
  have T:Tendsto (fun r:ℝ=>h/r) (𝓝[>] h) (𝓝 1):=by simpa only [div_self hp.ne'] using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi h))
  constructor
  · change Tendsto (fun r=>optShift Q h a (h/r)) atTop (𝓝 0)
    simpa only [Function.comp_def,opt_shift_zero] using U
  · exact (F.continuousAt (x:=(1:ℝ))).tendsto.comp T
#print axioms actual_opt_shift_constraint
#print axioms actual_opt_shift_endpoints
end AdS5CFT4.Gauge.STUOpticalAll
