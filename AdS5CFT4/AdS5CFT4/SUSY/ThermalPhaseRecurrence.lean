import AdS5CFT4.SUSY.ThermalLehmannRegular
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Genuine simultaneous recurrence of any finite
packet of real transition frequencies. Use the compact
product of actual unit phase disks and two separated
arbitrarily late members of a convergent subsequence.
No rational-frequency or common-period assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set Metric
open scoped Topology

lemma oscillation_time_add(ω s t:ℝ):
    oscillation ω (s+t)=oscillation ω s*oscillation ω t:=by
  unfold oscillation
  rw [←Complex.exp_add]
  push_cast
  congr 1
  ring

lemma phase_late_difference(ω t s:ℝ):
    ‖oscillation ω (t-s)-1‖=‖oscillation ω t-oscillation ω s‖:=by
  calc
    _=‖(oscillation ω (t-s)-1)*oscillation ω s‖:=by
      rw [Complex.norm_mul,oscillation_norm,mul_one]
    _=_:=by
      rw [sub_mul,one_mul,←oscillation_time_add,sub_add_cancel]

theorem actual_finite_phase_recurrence{I:Type*}[Fintype I](ω:I→ℝ)
    {ε:ℝ}(E:0<ε)(L:ℝ):
    ∃T:ℝ,L≤T ∧ 0<T ∧ ∀i,‖oscillation (ω i) T-1‖<ε:=by
  let B:ℝ:=max 1 L
  have BP:0<B:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let orbit:ℕ→I→ℂ:=fun n i=>oscillation (ω i) ((n:ℝ)*B)
  let K:Set (I→ℂ):=Set.pi univ (fun _=>closedBall (0:ℂ) 1)
  have C:IsCompact K:=isCompact_univ_pi (fun _=>isCompact_closedBall _ _)
  have O(n:ℕ):orbit n∈K:=by
    intro i _
    simp [orbit,mem_closedBall,dist_zero_right,oscillation_norm]
  obtain ⟨y,hy,φ,M,H⟩:=C.tendsto_subseq O
  have J(i:I):∀ᶠn in atTop,‖orbit (φ n) i-y i‖<ε/2:=by
    have Q:Tendsto (fun n=>orbit (φ n) i) atTop (𝓝 (y i)):=
      (continuous_apply i).continuousAt.tendsto.comp H
    rw [Metric.tendsto_nhds] at Q
    simpa only [dist_eq_norm] using Q (ε/2) (by positivity)
  have F:∀ᶠn in atTop,∀i,‖orbit (φ n) i-y i‖<ε/2:=eventually_all.mpr J
  obtain ⟨n,hn⟩:=eventually_atTop.1 F
  let a:ℝ:=(φ (n+1):ℝ)*B
  let b:ℝ:=(φ n:ℝ)*B
  have D:1≤(φ (n+1):ℝ)-(φ n:ℝ):=by
    have G:φ n+1≤φ (n+1):=M (by omega)
    have J:1+(φ n:ℝ)≤(φ (n+1):ℝ):=by exact_mod_cast (by omega : 1+φ n≤φ (n+1))
    linarith
  have P:B≤a-b:=by
    dsimp [a,b]
    nlinarith [mul_le_mul_of_nonneg_right D BP.le]
  refine ⟨a-b,(le_max_right 1 L).trans P,BP.trans_le P,?_⟩
  intro i
  rw [phase_late_difference]
  have A:‖oscillation (ω i) a-y i‖<ε/2:=hn _ (by omega) i
  have Z:‖oscillation (ω i) b-y i‖<ε/2:=hn _ le_rfl i
  have S:=norm_sub_le (oscillation (ω i) a-y i) (oscillation (ω i) b-y i)
  rw [show oscillation (ω i) a-y i-(oscillation (ω i) b-y i)=
    oscillation (ω i) a-oscillation (ω i) b by ring] at S
  linarith

#print axioms actual_finite_phase_recurrence
end AdS5CFT4.SUSY.ThermalLehmann
