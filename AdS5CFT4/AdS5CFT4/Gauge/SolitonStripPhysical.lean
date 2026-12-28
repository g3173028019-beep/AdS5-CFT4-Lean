import AdS5CFT4.Gauge.SolitonStripCap
import AdS5CFT4.Gauge.SolitonStripCutoff
/-! Return the compact-area crossing and actual finite maximal width
to physical turning radius. This avoids confusing the compact
endpoint b=0 or b=1 with an actual connected graph. -/
noncomputable section
namespace AdS5CFT4.Gauge.SolitonStrip
open Real Set Filter
open scoped Topology
theorem physical_turn_of_compact {b:ℝ}(hb:b∈Ioo (0:ℝ) 1):∃a:ℝ,1<a ∧ bval a=b:=by
  have U:sqrt b>0:=sqrt_pos.mpr hb.1
  have V:sqrt (sqrt b)>0:=sqrt_pos.mpr U
  have S:sqrt b<1:=by simpa using sqrt_lt_sqrt hb.1.le hb.2
  have R:sqrt (sqrt b)<1:=by simpa using sqrt_lt_sqrt U.le S
  refine ⟨1/sqrt (sqrt b),?_,?_⟩
  · exact (lt_div_iff₀ V).2 (by simpa using R)
  · unfold bval
    have Q:sqrt (sqrt b)^4=b:=by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt U.le,sq_sqrt hb.1.le]
    rw [one_div_pow,one_div_div, Q]
    simp [hb.1.ne']
theorem physical_maximum_width:
    ∃a:ℝ,1<a ∧ 0<2*halfCurve a 1 ∧ ∀r:ℝ,1<r→2*halfCurve r 1≤2*halfCurve a 1:=by
  obtain ⟨b,hb,P,M⟩:=genuine_finite_maximum
  obtain ⟨a,ha,E⟩:=physical_turn_of_compact hb
  refine ⟨a,ha,?_,?_⟩
  · rw [←actual_boundary_width ha,E];exact P
  · intro r hr
    rw [←actual_boundary_width hr,←actual_boundary_width ha,E]
    exact M (bval r) ⟨(bval_mem hr).1.le,(bval_mem hr).2.le⟩
theorem physical_equal_area_candidate:
    ∃a:ℝ,1<a ∧ 0<2*halfCurve a 1 ∧
      Tendsto (fun t=>connectedHalf a t-disconnectedHalf (radius a t)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  obtain ⟨b,hb,E⟩:=area_crossing
  obtain ⟨a,ha,F⟩:=physical_turn_of_compact hb
  refine ⟨a,ha,?_,?_⟩
  · rw [←actual_boundary_width ha,F]
    exact width_positive hb
  · have Q:=physical_difference_limit ha
    rw [F,E,mul_zero] at Q
    exact Q
#print axioms physical_turn_of_compact
#print axioms physical_maximum_width
#print axioms physical_equal_area_candidate
end AdS5CFT4.Gauge.SolitonStrip
