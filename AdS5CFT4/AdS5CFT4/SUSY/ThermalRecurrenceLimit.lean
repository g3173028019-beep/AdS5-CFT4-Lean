import AdS5CFT4.SUSY.ThermalUniformRecurrence
import AdS5CFT4.SUSY.ThermalLehmannCesaro
import AdS5CFT4.SUSY.ThermalResponseDensity

/-! Physical finite-reference thermal recurrence.
Even at arbitrarily late times the whole regularized
correlator repeats uniformly. A genuine permanent
late-time limit implies the entire correlator was
constant, independent of the interaction strength. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set Metric MeasureTheory
open scoped Topology Interval

theorem actual_mid_uniform_recurrence(d:Data){ε:ℝ}(E:0<ε)(L:ℝ):
    ∃T:ℝ,L≤T∧0<T∧∀t,‖midCorrelator d (t+T)-midCorrelator d t‖<ε:=
  actual_uniform_wave_recurrence (midWeight d) (gap d) (midWeight_nonneg d)
    (actual_midWeight_summable d) E L

lemma actual_real_wave_read(d:Data)(t:ℝ):correlator d t=waveSum (weight d) (gap d) t:=by
  unfold correlator waveSum
  exact tsum_congr (fun p=>real_cell_oscillation d p t)

theorem actual_real_uniform_recurrence(d:Data){ε:ℝ}(E:0<ε)(L:ℝ):
    ∃T:ℝ,L≤T∧0<T∧∀t:ℝ,‖correlator d (↑(t+T):ℂ)-correlator d t‖<ε:=by
  simp_rw [actual_real_wave_read]
  exact actual_uniform_wave_recurrence (weight d) (gap d) (weight_nonneg d)
    (actual_weight_summable d) E L

theorem recurrent_limit_constant(F:ℝ→ℂ)(R:∀ε>0,∀L:ℝ,∃T:ℝ,L≤T∧0<T∧∀t,‖F (t+T)-F t‖<ε)
    (c:ℂ)(H:Tendsto F atTop (𝓝 c))(t:ℝ):F t=c:=by
  by_contra N
  let ε:=‖F t-c‖/2
  have E:0<ε:=div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr N)) (by norm_num)
  rw [Metric.tendsto_nhds] at H
  obtain ⟨a,ha⟩:=eventually_atTop.1 (H ε E)
  obtain ⟨T,J,P,K⟩:=R ε E (a-t)
  have G:‖F (t+T)-c‖<ε:=by
    have L:a≤t+T:=by linarith
    simpa only [dist_eq_norm] using ha (t+T) L
  -- the triangle inequality through the arbitrarily late revival
  have Q:‖F t-c‖≤‖F (t+T)-F t‖+‖F (t+T)-c‖:=by
    have Y:=norm_add_le (F t-F (t+T)) (F (t+T)-c)
    rw [show F t-F (t+T)+(F (t+T)-c)=F t-c by ring,norm_sub_rev (F t) (F (t+T))] at Y
    exact Y
  have U:=K t
  dsimp [ε] at U G
  linarith

theorem actual_mid_limit_constant(d:Data)(c:ℂ)(H:Tendsto (midCorrelator d) atTop (𝓝 c))(t:ℝ):
    midCorrelator d t=c:=
  recurrent_limit_constant (midCorrelator d) (fun ε E L=>actual_mid_uniform_recurrence d E L) c H t

theorem actual_connected_mid_recurrence(d:Data){ε:ℝ}(E:0<ε)(L:ℝ):
    ∃T:ℝ,L≤T∧0<T∧∀t,‖(midCorrelator d (t+T)-plateau d)-(midCorrelator d t-plateau d)‖<ε:=by
  obtain ⟨T,A,B,C⟩:=actual_mid_uniform_recurrence d E L
  refine ⟨T,A,B,?_⟩
  intro t
  rw [show (midCorrelator d (t+T)-plateau d)-(midCorrelator d t-plateau d)=
    midCorrelator d (t+T)-midCorrelator d t by ring]
  exact C t

#print axioms actual_mid_uniform_recurrence
#print axioms actual_real_uniform_recurrence
#print axioms actual_mid_limit_constant
#print axioms actual_connected_mid_recurrence
end AdS5CFT4.SUSY.ThermalLehmann
