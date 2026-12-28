import AdS5CFT4.SUSY.PositiveCrossingVisiblePrimary
import AdS5CFT4.SUSY.RadialSpectralEffectiveLimit

/-! Actual universal finite-radius long-sector effective
dimension for the physical stress-multiplet correlator.
For positive radial time, its logarithmic slope is the
normalized first energy moment minus the genuine +4 block
shift. The derivative is minus the physical spectral
variance. The rigorous upper bound approaches the lowest
visible long PRIMARY under locally finite visible support. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter Set RadialSpectralInverse
open scoped Topology Classical

def effectiveDimension {ι:Type*}(d:ι→Datum)(t:ℝ):ℝ:=
  effectiveEnergy (aggregateWeight d) t-4

def radialVariance {ι:Type*}(d:ι→Datum)(t:ℝ):ℝ:=
  effectiveVariance (aggregateWeight d) t

lemma physical_reference_norm {ι:Type*}(d:ι→Datum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c)):
    Summable (fun e=>‖aggregateWeight d e‖):=by
  simpa only [Real.norm_of_nonneg (actual_aggregate_nonneg d _)] using
    (actual_aggregate_reference d hc cross).1

lemma physical_reference_zero {ι:Type*}(d:ι→Datum)(e:ℝ)(E:e<0):aggregateWeight d e=0:=
  actual_aggregate_lower d (by linarith)

theorem actual_finite_radius_log_derivative {ι:Type*}(d:ι→Datum){c t:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (N:∃e,0<aggregateWeight d e)(T:0<t):
    HasDerivAt (fun x=> -log (longRead d (radialTime x))-4*x) (effectiveDimension d t) t ∧
    HasDerivAt (effectiveDimension d) (-radialVariance d t) t ∧ 0≤radialVariance d t:=by
  obtain ⟨b,B⟩:=N
  have F:=physical_reference_norm d hc cross
  have L:=physical_reference_zero d
  have M:=moment_pos (aggregateWeight d) (actual_aggregate_nonneg d) F L b B T
  have D:=actual_log_energy (aggregateWeight d) F L T M
  have E:(fun x:ℝ=>-log (longRead d (radialTime x)))=ᶠ[𝓝 t]
      (fun x:ℝ=>-log (laplace (aggregateWeight d) x)):=by
    filter_upwards [Ioi_mem_nhds T] with x hx
    rw [actual_radial_laplace d hc cross hx]
  have G:=D.congr_of_eventuallyEq E
  have J:HasDerivAt (fun x:ℝ=>4*x) 4 t:=by simpa using (hasDerivAt_id t).const_mul (4:ℝ)
  exact ⟨G.sub J,(actual_energy_derivative (aggregateWeight d) F L T M).sub_const 4,
    true_variance_nonneg (aggregateWeight d) (actual_aggregate_nonneg d) M⟩

theorem actual_finite_radius_primary_bound {ι:Type*}(d:ι→Datum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (finite:∀b:ℝ,{e:ℝ|e≤b ∧ aggregateWeight d e≠0}.Finite)
    (N:∃e,aggregateWeight d e≠0):
    ∃i,0<weight (d i) ∧ (∀t>0,(d i).dim≤effectiveDimension d t) ∧
      Tendsto (effectiveDimension d) atTop (𝓝 ((d i).dim)):=by
  obtain ⟨a,A,L,T⟩:=actual_visible_leading d hc cross finite N
  obtain ⟨i,W,H⟩:=lowest_is_primary d hc cross A L
  have F:=physical_reference_norm d hc cross
  have K:=physical_reference_zero d
  refine ⟨i,W,?_,?_⟩
  · intro t ht
    have M:=moment_pos (aggregateWeight d) (actual_aggregate_nonneg d) F K a A ht
    have J:=effective_upper_bound (aggregateWeight d) (actual_aggregate_nonneg d)
      F K a L ht M
    unfold effectiveDimension
    linarith
  · have E:=(actual_effective_limit (aggregateWeight d) F K a L A).sub_const 4
    rw [H,add_sub_cancel_right] at E
    exact E

/-- Strict monotonic temperature-time decrease if two
actually distinct shifted energies have visible weight.
No assumption of nondegenerate primaries is needed. -/
theorem actual_effective_strict_slope {ι:Type*}(d:ι→Datum){c t:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (b e:ℝ)(B:0<aggregateWeight d b)(E:0<aggregateWeight d e)(D:b≠e)(T:0<t):
    deriv (effectiveDimension d) t<0:=by
  have F:=physical_reference_norm d hc cross
  have L:=physical_reference_zero d
  have M:=moment_pos (aggregateWeight d) (actual_aggregate_nonneg d) F L b B T
  rw [(actual_finite_radius_log_derivative d hc cross ⟨b,B⟩ T).2.1.deriv]
  exact neg_neg_of_pos (actual_variance_strict (aggregateWeight d) (actual_aggregate_nonneg d)
    F L b e B E D T M)

#print axioms actual_finite_radius_log_derivative
#print axioms actual_finite_radius_primary_bound
#print axioms actual_effective_strict_slope
end AdS5CFT4.SUSY.PositiveCrossing
