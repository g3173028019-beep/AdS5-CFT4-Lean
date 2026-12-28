import AdS5CFT4.Gauge.ThermalCubicFlux
/-! Actual scalar bilinear variation at fixed BF logarithmic source.
For any differentiable normalizable correction ψ=√x v with v→v0,
the renormalized mixed quadratic work against the exact regular
linear solution vanishes. This supplies the scalar part of the
tree-level stationary prescription, not a proof of existence of
the full nonlinear metric/scalar solution. Counterterm is the
standard BF Dirichlet one, in unit h=L=1, μ=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalCubic
open Real Set Filter MeasureTheory
open scoped Interval Topology
open AdS5CFT4.Gauge.MassThermal
structure NormalCorrection where
  v : ℝ→ℝ
  d : ℝ→ℝ
  jet : ∀x∈Ioc (0:ℝ) 1, HasDerivAt v (d x) x
  dc : ContinuousOn d (Ioc (0:ℝ) 1)
def correction(A:NormalCorrection)(x:ℝ):ℝ:=sqrt x*A.v x
def correctionD(A:NormalCorrection)(x:ℝ):ℝ:=A.v x/(2*sqrt x)+sqrt x*A.d x
def bareCross(A:NormalCorrection)(x:ℝ):ℝ:=
  4*(1-x)*profilePrime (1/2) x*correctionD A x-profile (1/2) x*correction A x/x^2
def crossBoundary(A:NormalCorrection)(x:ℝ):ℝ:=
  4*(1-x)*profilePrime (1/2) x*correction A x
def crossCT(A:NormalCorrection)(e:ℝ):ℝ:=
  (2*sqrt (1-e)+4*sqrt (1-e)/log e)*g e*A.v e
def renormalizedCross(A:NormalCorrection)(e:ℝ):ℝ:=
  (∫x in e..1,bareCross A x)+crossCT A e

theorem actual_correction_jet(A:NormalCorrection){x:ℝ}(hx:x∈Ioc (0:ℝ) 1):
    HasDerivAt (correction A) (correctionD A x) x:=by
  have J:=((hasDerivAt_id' x).sqrt hx.1.ne').mul (A.jet x hx)
  apply J.congr_deriv
  unfold correctionD
  ring
theorem actual_cross_boundary(A:NormalCorrection){x:ℝ}(hx:x∈Ioc (0:ℝ) 1):
    HasDerivAt (crossBoundary A) (bareCross A x) x:=by
  have J:=((((hasDerivAt_id' x).const_sub 1).mul
    (profile_second_jet (show 0<(1/2:ℝ) by norm_num) (by norm_num) hx.1)).mul (actual_correction_jet A hx)).const_mul 4
  have K:(fun y=>4*((fun x:ℝ=>1-x)*profilePrime (1/2)*correction A) y)=crossBoundary A:=by
    funext y
    simp only [crossBoundary,Pi.mul_apply]
    ring
  rw [K] at J
  apply J.congr_deriv
  have E:=actual_profile_eom (show 0<(1/2:ℝ) by norm_num) (by norm_num) hx.1
  unfold compactWave at E
  norm_num at E
  unfold bareCross
  simp only [Pi.mul_apply]
  field_simp [hx.1.ne']
  linear_combination 4*correction A x*E
theorem actual_cross_cutoff(A:NormalCorrection){e:ℝ}(he:e∈Ioo (0:ℝ) 1):
    (∫x in e..1,bareCross A x)= -crossBoundary A e:=by
  have C:ContinuousOn (crossBoundary A) (Icc e 1):=
    fun x hx=>(actual_cross_boundary A ⟨he.1.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt
  have V:ContinuousOn A.v (Icc e 1):=fun x hx=>(A.jet x ⟨he.1.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt
  have VD:ContinuousOn A.d (Icc e 1):=A.dc.mono (fun x hx=>⟨he.1.trans_le hx.1,hx.2⟩)
  have P:ContinuousOn (profile (1/2)) (Icc e 1):=
    fun x hx=>(profile_jet (by norm_num) (by norm_num) (he.1.trans_le hx.1)).continuousAt.continuousWithinAt
  have PD:ContinuousOn (profilePrime (1/2)) (Icc e 1):=
    fun x hx=>(profile_second_jet (by norm_num) (by norm_num) (he.1.trans_le hx.1)).continuousAt.continuousWithinAt
  have X:ContinuousOn (fun x:ℝ=>x) (Icc e 1):=continuousOn_id
  have S:ContinuousOn (fun x:ℝ=>sqrt x) (Icc e 1):=X.sqrt
  have CD:ContinuousOn (correctionD A) (Icc e 1):=by
    unfold correctionD
    exact (V.div (S.const_mul 2) (fun x hx=>by
      have Y:=sqrt_pos.mpr (he.1.trans_le hx.1);positivity)).add (S.mul VD)
  have F:ContinuousOn (bareCross A) (Icc e 1):=by
    unfold bareCross correction
    exact ((((continuousOn_const.sub X).const_mul 4).mul PD).mul CD).sub
      ((P.mul (S.mul V)).div (X.pow 2) (fun x hx=>pow_ne_zero _ (he.1.trans_le hx.1).ne'))
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le C
    (fun x hx=>actual_cross_boundary A ⟨he.1.trans hx.1,hx.2.le⟩)
    (F.intervalIntegrable_of_Icc he.2.le)
  have Z:crossBoundary A 1=0:=by simp [crossBoundary]
  rw [Z] at H
  simpa using H

theorem actual_boundary_expression(A:NormalCorrection){x:ℝ}(hx:x∈Ioo (0:ℝ) 1):
    crossBoundary A x=2*(1-x)*g x*A.v x+4*gFlux x*A.v x:=by
  have E:profilePrime (1/2) x=g x/(2*sqrt x)+sqrt x*gD x:=by
    have J:=((hasDerivAt_id' x).sqrt hx.1.ne').mul (g_jet hx.1)
    have K:=profile_jet (show 0<(1/2:ℝ) by norm_num) (by norm_num) hx.1
    have F:profile (1/2)=fun x=>sqrt x*g x:=by
      funext x
      unfold profile g
      rw [sqrt_eq_rpow]
    rw [F] at K
    have H:=K.unique J
    rw [H]
    ring
  unfold crossBoundary correction gFlux
  rw [E]
  field_simp [(sqrt_pos.mpr hx.1).ne']
  rw [sq_sqrt hx.1.le]
  ring

theorem squareRoot_remainder_limit:
    Tendsto (fun x=> (sqrt (1-x)-(1-x))*g x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have U:Tendsto (fun x:ℝ=>(22/π)*x^(11/12:ℝ)) (𝓝[>] 0) (𝓝 0):=by
    have H:ContinuousAt (fun x:ℝ=>x^(11/12:ℝ)) 0:=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    simpa [zero_rpow (by norm_num: (11/12:ℝ)≠0)] using
      (H.tendsto.mono_left nhdsWithin_le_nhds).const_mul (22/π)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    have S:sqrt (1-x)≤1:=by simpa using sqrt_le_sqrt (show 1-x≤1 by linarith [hx.1])
    have D:sqrt (1-x)^2=1-x:=sq_sqrt (sub_nonneg.mpr hx.2.le)
    have E:1-x≤sqrt (1-x):=by
      calc
        _=sqrt (1-x)^2:=D.symm
        _≤_:=by nlinarith [mul_nonneg (sqrt_nonneg (1-x)) (sub_nonneg.mpr S)]
    exact mul_nonneg (sub_nonneg.mpr E) (actual_gauss_positive hx).le
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    have S:sqrt (1-x)≤1:=by simpa using sqrt_le_sqrt (show 1-x≤1 by linarith [hx.1])
    calc
      _≤x*g x:=mul_le_mul_of_nonneg_right (by linarith) (actual_gauss_positive hx).le
      _≤x*((22/π)*x^(-(1/12):ℝ)):=mul_le_mul_of_nonneg_left (actual_gauss_bound hx) hx.1.le
      _=_:=by
        have Y:x*x^(-(1/12):ℝ)=x^(11/12:ℝ):=by
          calc
            _=x^(1:ℝ)*x^(-(1/12):ℝ):=by rw [rpow_one]
            _=_:=by rw [←rpow_add hx.1];norm_num
        calc
          _=(22/π)*(x*x^(-(1/12):ℝ)):=by ring
          _=_:=by rw [Y]

theorem actual_fixed_source_stationary (A:NormalCorrection){v0:ℝ}
    (normal:Tendsto A.v (𝓝[>] (0:ℝ)) (𝓝 v0)):
    Tendsto (renormalizedCross A) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have F:=actual_flux_limit
  rw [actual_flux_coefficient] at F
  have S:Tendsto (fun e:ℝ=>sqrt (1-e)) (𝓝[>] 0) (𝓝 1):=by
    have C:ContinuousAt (fun e:ℝ=>sqrt (1-e)) 0:=by fun_prop
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  have L: Tendsto (fun e=>2*((sqrt (1-e)-(1-e))*g e)-4*gFlux e+4*sqrt (1-e)*(g e/log e))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    convert (((squareRoot_remainder_limit.const_mul 2).sub (F.const_mul 4)).add
      ((S.const_mul 4).mul genuine_log_ratio)) using 1
    ring
  have J:=L.mul normal
  simp only [zero_mul] at J
  apply J.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with e he
  unfold renormalizedCross crossCT
  rw [actual_cross_cutoff A he,actual_boundary_expression A he]
  ring
#print axioms actual_cross_boundary
#print axioms actual_cross_cutoff
#print axioms actual_fixed_source_stationary
end AdS5CFT4.Gauge.ThermalCubic
