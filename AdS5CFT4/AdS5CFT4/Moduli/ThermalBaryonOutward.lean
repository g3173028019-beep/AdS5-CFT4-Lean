import AdS5CFT4.Moduli.ThermalBaryonThreshold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! An actual regular outward string on every finite r≥R with
positive/zero horizontal momentum. The first integral follows from
the measured black D3 Nambu--Goto density. Endpoint angle
determines the momentum explicitly. A finite UV radius follows
from the same integrable compact radial coordinate. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real Filter Set MeasureTheory ThermalSchwinger
open scoped Topology Interval

def pExt(P:Params)(γ:ℝ):ℝ:=γ*opt P P.R
def outSlope(P:Params)(γ r:ℝ):ℝ:=pExt P γ/(opt P r*sqrt ((opt P r)^2-(pExt P γ)^2))
def outProfile(P:Params)(γ r:ℝ):ℝ:=∫t in P.R..r,outSlope P γ t

theorem opt_square(P:Params){r:ℝ}(hr:P.H<r):
    (opt P r)^2=(r^4-P.H^4)/P.L^4:=by
  unfold opt A
  rw [div_pow,sq_sqrt]
  · ring
  · exact sub_nonneg.mpr (pow_lt_pow_left₀ hr P.Hp.le (by decide:4≠0)).le

theorem opt_mono(P:Params){r:ℝ}(hr:P.R≤r):opt P P.R≤opt P r:=by
  have R:=radius_pos P P.HR
  apply (sq_le_sq₀ (optPos P P.HR).le (optPos P (P.HR.trans_le hr)).le).1
  rw [opt_square P P.HR,opt_square P (P.HR.trans_le hr)]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀ R.le hr 4) _) (by positivity)

theorem p_small(P:Params){γ r:ℝ}(G:γ∈Ico (0:ℝ) 1)(hr:P.R≤r):
    0≤pExt P γ ∧ pExt P γ<opt P r:=by
  unfold pExt
  have O:=optPos P P.HR
  exact ⟨mul_nonneg G.1 O.le,(by simpa using mul_lt_mul_of_pos_right G.2 O : γ*opt P P.R<opt P P.R).trans_le (opt_mono P hr)⟩

theorem outDenPos(P:Params){γ r:ℝ}(G:γ∈Ico (0:ℝ) 1)(hr:P.R≤r):
    0<(opt P r)^2-(pExt P γ)^2:=by
  have Q:=p_small P G hr
  exact sub_pos.mpr (sq_lt_sq₀ Q.1 (optPos P (P.HR.trans_le hr)).le |>.2 Q.2)

theorem outSlope_cont(P:Params){γ r:ℝ}(G:γ∈Ico (0:ℝ) 1)(hr:P.R≤r):
    ContinuousAt (outSlope P γ) r:=by
  have d:0<sqrt ((opt P r)^2-(pExt P γ)^2):=sqrt_pos.mpr (outDenPos P G hr)
  have o:=optPos P (P.HR.trans_le hr)
  have C:Continuous (opt P):=by unfold opt A;fun_prop (disch:=positivity [P.Lp])
  unfold outSlope
  have A:ContinuousAt (fun t:ℝ=>sqrt ((opt P t)^2-(pExt P γ)^2)) r:=by fun_prop
  exact continuousAt_const.div (C.continuousAt.mul A) (mul_ne_zero o.ne' d.ne')

theorem outward_profile_deriv(P:Params){γ r:ℝ}(G:γ∈Ico (0:ℝ) 1)(hr:P.R≤r):
    HasDerivAt (outProfile P γ) (outSlope P γ r) r:=by
  unfold outProfile
  apply intervalIntegral.integral_hasDerivAt_right (a:=P.R)
  · exact ContinuousOn.intervalIntegrable_of_Icc hr (fun t T=>(outSlope_cont P G T.1).continuousWithinAt)
  · apply StronglyMeasurable.stronglyMeasurableAtFilter
    apply Measurable.stronglyMeasurable;unfold outSlope opt A pExt;fun_prop
  · exact outSlope_cont P G hr

theorem actual_outward_speed(P:Params){γ r:ℝ}(G:γ∈Ico (0:ℝ) 1)(hr:P.R≤r):
    speed P r (outSlope P γ r) 1=opt P r/sqrt ((opt P r)^2-(pExt P γ)^2):=by
  have o:=optPos P (P.HR.trans_le hr)
  have d:=outDenPos P G hr
  rw [actual_speed P (P.HR.trans_le hr)]
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  unfold outSlope
  rw [div_pow,div_pow,mul_pow,sq_sqrt d.le]
  field_simp [o.ne',d.ne'] <;>ring

theorem actual_outward_momentum(P:Params){γ r:ℝ}(G:γ∈Ico (0:ℝ) 1)(hr:P.R≤r):
    opt P r^2*outSlope P γ r/speed P r (outSlope P γ r) 1=pExt P γ:=by
  rw [actual_outward_speed P G hr]
  unfold outSlope
  field_simp [(optPos P (P.HR.trans_le hr)).ne',(sqrt_pos.mpr (outDenPos P G hr)).ne']
  <;>ring

theorem endpoint_cosine(P:Params){γ:ℝ}(G:γ∈Ico (0:ℝ) 1):
    cosAngle P P.R (outSlope P γ P.R)=sqrt (1-γ^2):=by
  unfold cosAngle
  rw [actual_outward_speed P G le_rfl]
  have O:=optPos P P.HR
  have A:0≤1-γ^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr G.2.le) (show 0≤1+γ by linarith [G.1])]
  unfold pExt
  rw [show (opt P P.R)^2-(γ*opt P P.R)^2=(opt P P.R)^2*(1-γ^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq O.le]
  field_simp [O.ne']

theorem actual_balanced_outward(P:Params){N k:ℝ}(Np:0<N)(kp:0<k)(K:k≤N)
    (B:ratio P P.R≤maxRatio (k/N)):
    ∃γ∈Ico (0:ℝ) 1,netForce P N k P.R (outSlope P γ P.R)=0:=by
  have ap:=div_pos kp Np
  have c1:requiredAngle P (k/N) P.R≤1:=(angle_iff_ratio P ap P.HR).2 B
  have cp:=angle_positive P ap ((div_le_one Np).2 K) P.HR
  let c:=requiredAngle P (k/N) P.R
  let γ:=sqrt (1-c^2)
  have C:0≤1-c^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr c1) (show 0≤1+c by linarith)]
  have S:γ^2=1-c^2:=sq_sqrt C
  have G:γ∈Ico (0:ℝ) 1:=⟨sqrt_nonneg _,by
    have Q:1-c^2<1:=by nlinarith [sq_pos_of_pos cp]
    simpa [γ] using sqrt_lt_sqrt C Q⟩
  refine ⟨γ,G,(actual_balance P Np kp).2 ?_⟩
  rw [endpoint_cosine P G,S,sub_sub_cancel,sqrt_sq cp.le]

#print axioms outward_profile_deriv
#print axioms actual_outward_momentum
#print axioms endpoint_cosine
#print axioms actual_balanced_outward
end AdS5CFT4.Moduli.ThermalBaryon
