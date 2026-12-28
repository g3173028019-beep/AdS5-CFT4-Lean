import AdS5CFT4.Gauge.STURCurrentModeMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! The exact three-charge compact radial clock. Its positive
nonextremal polynomial factor had already been derived from the
original STU EF geometry. The clock is an actual real integral,
finite at the boundary and divergent at the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real Filter Set MeasureTheory AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUTensor
open scoped Topology Interval

def T (Q:Charge)(h y:ℝ):ℝ:=∫z in (0:ℝ)..y,1/black Q h z

theorem black_cont (Q:Charge)(h:ℝ)(qp:∀i,0≤Q i):
    Continuous (black Q h):=by
  unfold black lapseC
  have A:Continuous (fun y=>h/(1:ℝ)^2*(1+y)*b Q h y):=by unfold b;fun_prop
  have B:Continuous (fun y=>sqrt (g Q h y)):=by unfold g;fun_prop
  exact (continuous_const.sub continuous_id).mul (A.div B (fun y=>(sqrt_pos.mpr (g_pos qp h y)).ne'))

theorem T_jet {Q:Charge}{h y:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+s1 Q h-s3 Q h)(hy:y∈Ico 0 1):
    HasDerivAt (T Q h) (1/black Q h y) y:=by
  have C (z:ℝ)(hz:z∈Ico 0 1):ContinuousAt (fun t=>1/black Q h t) z:=
    continuousAt_const.div (black_cont Q h qp).continuousAt (black_positive hp qp temp hz).ne'
  have I:ContinuousOn (fun z=>1/black Q h z) (uIcc 0 y):=by
    intro z hz
    rw [uIcc_of_le hy.1] at hz
    exact (C z ⟨hz.1,hz.2.trans_lt hy.2⟩).continuousWithinAt
  have M:Measurable (fun z=>1/black Q h z):=measurable_const.div (black_cont Q h qp).measurable
  exact intervalIntegral.integral_hasDerivAt_right I.intervalIntegrable
    M.stronglyMeasurable.stronglyMeasurableAtFilter (C y hy)

theorem T0(Q:Charge)(h:ℝ):T Q h 0=0:=by simp [T]

def clockBound (Q:Charge)(h:ℝ):ℝ:=2*h*(2+s1 Q h)

theorem bound_pos {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):0<clockBound Q h:=by
  unfold clockBound s1 a
  positivity [qp 0,qp 1,qp 2]

theorem black_upper {Q:Charge}{h y:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+s1 Q h-s3 Q h)(hy:y∈Ico 0 1):
    black Q h y≤clockBound Q h*(1-y):=by
  have A(i:Fin 3):1≤1+a Q h i*y^2:=le_add_of_nonneg_right (by unfold a;positivity [qp i])
  have G:1≤g Q h y:=by
    unfold g;exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (A 0) (A 1)) (A 2)
  have S:1≤sqrt (g Q h y):=by nth_rewrite 1 [←sqrt_one];exact sqrt_le_sqrt G
  have s1p:0≤s1 Q h:=by unfold s1 a;positivity [qp 0,qp 1,qp 2]
  have s3p:0≤s3 Q h:=by unfold s3 a;positivity [qp 0,qp 1,qp 2]
  have bU:b Q h y≤2+s1 Q h:=by
    unfold b
    have y2:y^2≤1:=pow_le_one₀ hy.1 hy.2.le
    nlinarith [mul_nonneg s3p (pow_nonneg hy.1 4),
      mul_nonneg (by linarith:0≤1+s1 Q h) (show 0≤1-y^2 by linarith)]
  have bp:=b_pos qp h temp hy.1 hy.2.le
  have L:0≤h*(1+y)*b Q h y:=by positivity [hy.1,bp]
  unfold black lapseC clockBound
  norm_num
  calc
    _≤(1-y)*(h*(1+y)*b Q h y):=mul_le_mul_of_nonneg_left (div_le_self L S) (sub_nonneg.mpr hy.2.le)
    _≤(1-y)*(2*h*(2+s1 Q h)):=by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hy.2.le)
      calc
        _≤h*(2:ℝ)*b Q h y:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hp.le) bp.le
        _≤_:=by simpa only [mul_comm h (2:ℝ)] using mul_le_mul_of_nonneg_left bU (by positivity:0≤h*2)
    _=_:=by ring

theorem T_lower {Q:Charge}{h y:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+s1 Q h-s3 Q h)(hy:y∈Ico 0 1):
    -log (1-y)/clockBound Q h≤T Q h y:=by
  let C:=clockBound Q h
  have cp:0<C:=bound_pos hp qp
  let f:=fun z=>T Q h z+log (1-z)/C
  have J:∀z∈Ico (0:ℝ) 1,HasDerivAt f (1/black Q h z-1/(C*(1-z))) z:=by
    intro z hz
    have N:1-z≠0:=(sub_pos.mpr hz.2).ne'
    have D:=(((hasDerivAt_id' z).const_sub 1).log N).div_const C
    apply ((T_jet hp qp temp hz).add D).congr_deriv
    field_simp [N,cp.ne'] <;>ring
  have A:MonotoneOn f (Ico (0:ℝ) 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) (fun z hz=>(J z hz).continuousAt.continuousWithinAt)
    · intro z hz;exact (J z (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz0:=interior_subset hz
      rw [(J z hz0).deriv]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (black_positive hp qp temp hz0) (black_upper hp qp temp hz0))
  have E:=A (show (0:ℝ)∈Ico 0 1 by norm_num) hy hy.1
  have Z:f 0=0:=by simp [f,T0]
  rw [Z] at E
  dsimp [f,C] at E
  rw [neg_div]
  linarith

theorem T_horizon {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+s1 Q h-s3 Q h):
    Tendsto (T Q h) (𝓝[<] (1:ℝ)) atTop:=by
  have B:Tendsto (fun z:ℝ=>1-z) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have C:Continuous (fun z:ℝ=>1-z):=by fun_prop
      simpa using C.continuousAt (x:=(1:ℝ)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz:z<1)
      exact sub_pos.mpr hz
  have D:=tendsto_log_nhdsGT_zero.comp B
  have C:=bound_pos hp qp
  have L:=D.const_mul_atBot_of_neg (show -1/clockBound Q h<0 from div_neg_of_neg_of_pos (by norm_num) C)
  refine tendsto_atTop_mono' _ ?_ L
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with z hz zp
  have E:=T_lower hp qp temp ⟨zp.le,hz⟩
  change (-1/clockBound Q h)*log (1-z)≤T Q h z
  convert E using 1 <;>ring

theorem physical_clock {Q:Charge}{h y:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+s1 Q h-s3 Q h)(hy:y∈exterior):
    deriv (T Q h) y=h/y^2*cEF Q (h/y)/fEF Q (horizonM Q h) 1 (h/y):=by
  rw [(T_jet hp qp temp ⟨hy.1.le,hy.2⟩).deriv]
  have E:=actual_lapse_compact (Q:=Q) (by norm_num:0<(1:ℝ)) hp qp hy.1
  unfold black;rw [E]
  have P:0<black Q h y:=black_positive hp qp temp ⟨hy.1.le,hy.2⟩
  have c:0<cEF Q (h/y):=by unfold cEF;positivity [root_pos Q (h/y),hy.1]
  have f:fEF Q (horizonM Q h) 1 (h/y)≠0:=by
    intro z;unfold black at P;rw [E,z,mul_zero,zero_div] at P;exact (lt_irrefl _ P)
  field_simp [hp.ne',hy.1.ne',c.ne',f] <;>ring

#print axioms T_jet
#print axioms T_horizon
#print axioms physical_clock
end AdS5CFT4.Gauge.STURCurrentMode
