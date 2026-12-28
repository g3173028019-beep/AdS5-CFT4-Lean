import AdS5CFT4.Gauge.FluidShockLogistic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
/-! Real integral clock for arbitrary continuous positive
mobility on a compact velocity interval. Establishes a genuinely
global invertible clock, not just a local autonomous ODE. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real Filter Set MeasureTheory
open scoped Topology Interval
def clockKernel(a b:ℝ)(M:ℝ→ℝ)(y:ℝ):ℝ:=1/((b-a)*M (vel a b y))
def clock(a b:ℝ)(M:ℝ→ℝ)(y:ℝ):ℝ:=∫t in (0:ℝ)..y,clockKernel a b M t
theorem kernel_cont {a b:ℝ}(hab:a<b){M:ℝ→ℝ}(cont:ContinuousOn M (Icc a b))
    (pos:∀v∈Icc a b,0<M v):Continuous (clockKernel a b M):=by
  have C:Continuous (fun y=>M (vel a b y)):=continuousOn_univ.mp
    (cont.comp (vel_cont a b).continuousOn (fun y _=>Ioo_subset_Icc_self (vel_mem hab y)))
  unfold clockKernel
  apply continuous_const.div (C.const_mul (b-a))
  intro y
  exact mul_ne_zero (sub_pos.mpr hab).ne' (pos _ (Ioo_subset_Icc_self (vel_mem hab y))).ne'
theorem clock_jet {a b:ℝ}(hab:a<b){M:ℝ→ℝ}(cont:ContinuousOn M (Icc a b))
    (pos:∀v∈Icc a b,0<M v)(y:ℝ):
    HasDerivAt (clock a b M) (clockKernel a b M y) y:=by
  have C:=kernel_cont hab cont pos
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
theorem kernel_pos {a b:ℝ}(hab:a<b){M:ℝ→ℝ}(pos:∀v∈Icc a b,0<M v)(y:ℝ):
    0<clockKernel a b M y:=by
  unfold clockKernel
  positivity [sub_pos.mpr hab,pos (vel a b y) (Ioo_subset_Icc_self (vel_mem hab y))]
theorem clock_strict {a b:ℝ}(hab:a<b){M:ℝ→ℝ}(cont:ContinuousOn M (Icc a b))
    (pos:∀v∈Icc a b,0<M v):StrictMono (clock a b M):=by
  apply strictMono_of_deriv_pos
  intro y
  rw [(clock_jet hab cont pos y).deriv]
  exact kernel_pos hab pos y
theorem clock_zero(a b:ℝ)(M:ℝ→ℝ):clock a b M 0=0:=by unfold clock;simp
theorem clock_bounds {a b:ℝ}(hab:a<b){M:ℝ→ℝ}(cont:ContinuousOn M (Icc a b))
    (pos:∀v∈Icc a b,0<M v):
    ∃c>0,(∀y≥0,c*y≤clock a b M y) ∧ (∀y≤0,clock a b M y≤c*y):=by
  obtain ⟨v,hv,maxM⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) cont
  let c:=1/((b-a)*M v)
  have cp:0<c:=by unfold c;positivity [sub_pos.mpr hab,pos v hv]
  have B:∀y,c≤clockKernel a b M y:=by
    intro y
    apply one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hab) (pos _ (Ioo_subset_Icc_self (vel_mem hab y))))
    exact mul_le_mul_of_nonneg_left (maxM (Ioo_subset_Icc_self (vel_mem hab y))) (sub_nonneg.mpr hab.le)
  let f:=fun y:ℝ=>clock a b M y-c*y
  have D:∀y,HasDerivAt f (clockKernel a b M y-c) y:=by
    intro y
    simpa [f] using (clock_jet hab cont pos y).fun_sub ((hasDerivAt_id' y).const_mul c)
  have N:Monotone f:=monotone_of_deriv_nonneg (fun y=>(D y).differentiableAt)
    (fun y=>by rw [(D y).deriv];exact sub_nonneg.mpr (B y))
  have f0:f 0=0:=by unfold f;rw [clock_zero];ring
  refine ⟨c,cp,?_,?_⟩
  · intro y hy
    have E:=N hy
    rw [f0] at E
    exact sub_nonneg.mp E
  · intro y hy
    have E:=N hy
    rw [f0] at E
    exact sub_nonpos.mp E
theorem clock_surj {a b:ℝ}(hab:a<b){M:ℝ→ℝ}(cont:ContinuousOn M (Icc a b))
    (pos:∀v∈Icc a b,0<M v):Function.Surjective (clock a b M):=by
  obtain ⟨c,cp,lo,hi⟩:=clock_bounds hab cont pos
  have C:Continuous (clock a b M):=continuous_iff_continuousAt.mpr
    (fun y=>(clock_jet hab cont pos y).continuousAt)
  intro z
  let R:=(|z|+1)/c
  have Rp:0<R:=by unfold R;positivity
  have E:c*R=|z|+1:=by unfold R;field_simp [cp.ne'] <;>ring
  have A:clock a b M (-R)≤z:=by
    have P:=hi (-R) (by linarith)
    linarith [neg_abs_le z]
  have B:z≤clock a b M R:=by
    have P:=lo R Rp.le
    linarith [le_abs_self z]
  obtain ⟨y,_,hy⟩:=intermediate_value_Icc (by linarith : -R≤R) C.continuousOn ⟨A,B⟩
  exact ⟨y,hy⟩
theorem clock_iso {a b:ℝ}(hab:a<b){M:ℝ→ℝ}(cont:ContinuousOn M (Icc a b))
    (pos:∀v∈Icc a b,0<M v):
    ∃e:ℝ≃oℝ,∀y,e y=clock a b M y:=by
  exact ⟨StrictMono.orderIsoOfSurjective (clock a b M) (clock_strict hab cont pos) (clock_surj hab cont pos),fun _=>rfl⟩
#print axioms clock_jet
#print axioms clock_bounds
#print axioms clock_surj
#print axioms clock_iso
end AdS5CFT4.Gauge.FluidShock
