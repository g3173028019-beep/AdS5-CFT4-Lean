import AdS5CFT4.Gauge.RNScalarThresholdTrials
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-! Each variational test is an actual globally C¹ compact function on
the open radial interval, with the same integrals on [0,1]. Construct
the extension by integrating its zero-extended continuous derivative,
so the actual interface derivative and normalization are not assumptions. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set MeasureTheory AdS5CFT4.Gauge.RNScalar
open scoped Interval Topology

def extendedD(t:Trial):ℝ→ℝ:=(Icc t.l t.r).piecewise t.DY (fun _=>0)
def extendedY(t:Trial)(x:ℝ):ℝ:=∫u in t.l..x,extendedD t u

theorem extendedD_inside(t:Trial){x:ℝ}(hx:x∈Icc t.l t.r):extendedD t x=t.DY x:=
  Set.piecewise_eq_of_mem _ _ _ hx
theorem extendedD_outside(t:Trial){x:ℝ}(hx:x∉Icc t.l t.r):extendedD t x=0:=
  Set.piecewise_eq_of_notMem _ _ _ hx
theorem extendedD_cont(t:Trial):Continuous (extendedD t):=by
  unfold extendedD
  apply continuous_piecewise
  · intro x hx
    rw [frontier_Icc t.lr.le] at hx
    rcases hx with h|h
    · rw [h];exact t.zeroDL
    · have E:x=t.r:=h
      rw [E];exact t.zeroDR
  · rw [isClosed_Icc.closure_eq];exact t.dyc
  · exact continuousOn_const

theorem extension_jet(t:Trial)(x:ℝ):HasDerivAt (extendedY t) (extendedD t x) x:=
  intervalIntegral.integral_hasDerivAt_right ((extendedD_cont t).intervalIntegrable _ _)
    (extendedD_cont t).stronglyMeasurable.stronglyMeasurableAtFilter
    (extendedD_cont t).continuousAt

theorem extendedY_inside(t:Trial){x:ℝ}(hx:x∈Icc t.l t.r):extendedY t x=t.Y x:=by
  unfold extendedY
  have B:(Icc t.l x)⊆Icc t.l t.r:=fun u hu=>⟨hu.1,hu.2.trans hx.2⟩
  have C:IntervalIntegrable t.DY volume t.l x:=by
    have D:=t.dyc.mono B
    rw [←uIcc_of_le hx.1] at D
    exact D.intervalIntegrable
  have I:(∫u in t.l..x,extendedD t u)=∫u in t.l..x,t.DY u:=by
    apply intervalIntegral.integral_congr_Ioo_of_le hx.1
    intro u hu
    exact extendedD_inside t (B ⟨hu.1.le,hu.2.le⟩)
  rw [I,intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1 (t.yc.mono B)
    (fun u hu=>(t.actual u ⟨hu.1,hu.2.trans_le hx.2⟩).hasDerivWithinAt) C,t.zeroL,sub_zero]

theorem extendedY_below(t:Trial){x:ℝ}(hx:x≤t.l):extendedY t x=0:=by
  unfold extendedY
  rw [intervalIntegral.integral_symm x t.l]
  have I:(∫u in x..t.l,extendedD t u)=∫u in x..t.l,(0:ℝ):=by
    apply intervalIntegral.integral_congr_Ioo_of_le hx
    intro u hu
    exact extendedD_outside t (fun h=>not_lt_of_ge h.1 hu.2)
  rw [I];simp

theorem extendedY_above(t:Trial){x:ℝ}(hx:t.r≤x):extendedY t x=0:=by
  have I:(∫u in t.r..x,extendedD t u)=∫u in t.r..x,(0:ℝ):=by
    apply intervalIntegral.integral_congr_Ioo_of_le hx
    intro u hu;exact extendedD_outside t (fun h=>not_lt_of_ge h.2 hu.1)
  have A:=intervalIntegral.integral_add_adjacent_intervals
    ((extendedD_cont t).intervalIntegrable (μ:=volume) t.l t.r) ((extendedD_cont t).intervalIntegrable (μ:=volume) t.r x)
  change extendedY t t.r+_ =extendedY t x at A
  rw [extendedY_inside t ⟨t.lr.le,le_rfl⟩,t.zeroR,I] at A
  simpa using A.symm

theorem extendedY_outside(t:Trial){x:ℝ}(hx:x∉Icc t.l t.r):extendedY t x=0:=by
  rcases lt_or_ge x t.l with B|B
  · exact extendedY_below t B.le
  · exact extendedY_above t (le_of_not_ge (fun C=>hx ⟨B,C⟩))

theorem genuine_extension_C1(t:Trial):ContDiff ℝ 1 (extendedY t):=by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x=>(extension_jet t x).differentiableAt,?_⟩
  rw [show deriv (extendedY t)=extendedD t from funext (fun x=>(extension_jet t x).deriv)]
  exact extendedD_cont t

theorem extension_cont(t:Trial):Continuous (extendedY t):=(genuine_extension_C1 t).continuous

theorem integrate_supported(t:Trial){f:ℝ→ℝ}(C:Continuous f)
    (Z:∀x∉Icc t.l t.r,f x=0): (∫x in (0:ℝ)..1,f x)=∫x in t.l..t.r,f x:=by
  have A:(∫x in (0:ℝ)..t.l,f x)=∫x in (0:ℝ)..t.l,(0:ℝ):=by
    apply intervalIntegral.integral_congr_Ioo_of_le t.l0.le
    intro x hx;exact Z x (fun h=>not_lt_of_ge h.1 hx.2)
  have B:(∫x in t.r..(1:ℝ),f x)=∫x in t.r..(1:ℝ),(0:ℝ):=by
    apply intervalIntegral.integral_congr_Ioo_of_le t.r1.le
    intro x hx;exact Z x (fun h=>not_lt_of_ge h.2 hx.1)
  have J:=intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable (μ:=volume) 0 t.l) (C.intervalIntegrable (μ:=volume) t.l t.r)
  have K:=intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable (μ:=volume) 0 t.r) (C.intervalIntegrable (μ:=volume) t.r 1)
  rw [A] at J
  rw [B,←J] at K
  simpa using K.symm

theorem extended_mass(t:Trial):(∫x in (0:ℝ)..1,x*(extendedY t x)^2)=normMass t:=by
  have C:Continuous (fun x:ℝ=>x*(extendedY t x)^2):=continuous_id.mul ((extension_cont t).pow 2)
  rw [integrate_supported t C (fun x hx=>by rw [extendedY_outside t hx];ring)]
  unfold normMass
  apply intervalIntegral.integral_congr_Ioo_of_le t.lr.le
  intro x hx
  dsimp only
  rw [extendedY_inside t ⟨hx.1.le,hx.2.le⟩]

theorem extended_kinetic(t:Trial):(∫x in (0:ℝ)..1,neutralP x*(extendedD t x)^2)=kinetic t:=by
  have C:Continuous neutralP:=by unfold neutralP;fun_prop
  have E:Continuous (fun x=>neutralP x*(extendedD t x)^2):=C.mul ((extendedD_cont t).pow 2)
  rw [integrate_supported t E (fun x hx=>by rw [extendedD_outside t hx];ring)]
  unfold kinetic
  apply intervalIntegral.integral_congr_Ioo_of_le t.lr.le
  intro x hx
  dsimp only
  rw [extendedD_inside t ⟨hx.1.le,hx.2.le⟩]

def normalizedY(t:Trial)(x:ℝ):ℝ:=extendedY t x/sqrt (normMass t)
def normalizedD(t:Trial)(x:ℝ):ℝ:=extendedD t x/sqrt (normMass t)

theorem normalized_jet(t:Trial)(x:ℝ):HasDerivAt (normalizedY t) (normalizedD t x) x:=
  (extension_jet t x).div_const _

theorem normalizedY_cont(t:Trial):Continuous (normalizedY t):=
  (extension_cont t).div_const _
theorem normalizedD_cont(t:Trial):Continuous (normalizedD t):=
  (extendedD_cont t).div_const _

theorem normalized_mass(t:Trial):(∫x in (0:ℝ)..1,x*(normalizedY t x)^2)=1:=by
  have h:(sqrt (normMass t))^2=normMass t:=sq_sqrt (normMass_positive t).le
  unfold normalizedY
  simp only [div_pow,h,←mul_div_assoc]
  rw [intervalIntegral.integral_div,extended_mass,div_self (normMass_positive t).ne']

theorem normalized_kinetic(t:Trial):
    (∫x in (0:ℝ)..1,neutralP x*(normalizedD t x)^2)=kineticRatio t:=by
  have h:(sqrt (normMass t))^2=normMass t:=sq_sqrt (normMass_positive t).le
  unfold normalizedD
  simp only [div_pow,h,←mul_div_assoc]
  rw [intervalIntegral.integral_div,extended_kinetic]
  rfl

#print axioms normalized_mass
#print axioms normalized_kinetic
#print axioms genuine_extension_C1
#print axioms extended_mass
#print axioms extended_kinetic
end AdS5CFT4.Gauge.RNScalar.Threshold
