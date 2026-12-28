import AdS5CFT4.SUSY.ThermalPhaseRecurrence
import Mathlib.Analysis.Normed.Group.Tannery

/-! Actual uniformly recurrent time dependence of an
absolutely summable discrete Lehmann measure. Finite
phase recurrence is combined with the physical
uniform-in-time spectral tail, with no minimal gaps or
commensurability assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set Metric Finset
open scoped Topology
variable {I:Type*}

def waveCell (w ω:I→ℝ)(i:I)(t:ℝ):ℂ:=(w i:ℂ)*oscillation (ω i) t
def waveSum(w ω:I→ℝ)(t:ℝ):ℂ:=∑'i,waveCell w ω i t

lemma waveCell_norm(w ω:I→ℝ)(P:∀i,0≤w i)(i:I)(t:ℝ):‖waveCell w ω i t‖=w i:=by
  unfold waveCell
  rw [Complex.norm_mul,Complex.norm_real,Real.norm_of_nonneg (P i),oscillation_norm,mul_one]

lemma waveCell_diff_norm(w ω:I→ℝ)(P:∀i,0≤w i)(i:I)(t T:ℝ):
    ‖waveCell w ω i (t+T)-waveCell w ω i t‖=w i*‖oscillation (ω i) T-1‖:=by
  have H:waveCell w ω i (t+T)-waveCell w ω i t=
      (w i:ℂ)*oscillation (ω i) t*(oscillation (ω i) T-1):=by
    unfold waveCell
    rw [oscillation_time_add]
    ring
  rw [H,Complex.norm_mul,Complex.norm_mul,Complex.norm_real,Real.norm_of_nonneg (P i),oscillation_norm,mul_one]

lemma waveCell_diff_bound(w ω:I→ℝ)(P:∀i,0≤w i)(i:I)(t T:ℝ):
    ‖waveCell w ω i (t+T)-waveCell w ω i t‖≤2*w i:=by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [waveCell_norm w ω P,waveCell_norm w ω P,two_mul]

lemma finite_tail(w:I→ℝ)(S:Summable w){ε:ℝ}(E:0<ε):
    ∃s:Finset I,(∑'i:(sᶜ:Set I),w i)<ε:=by
  classical
  obtain ⟨s,hs⟩ : ∃s:Finset I,dist (∑i∈s,w i) (∑'i,w i)<ε:=by
    have H:=S.hasSum
    rw [HasSum,Metric.tendsto_nhds] at H
    exact Eventually.exists (H ε E)
  refine ⟨s,?_⟩
  have H:∑i∈s,w i+(∑'i:(sᶜ:Set I),w i)=∑'i,w i:=S.sum_add_tsum_compl
  have J:(∑'i:(sᶜ:Set I),w i)=(∑'i,w i)-(∑i∈s,w i):=by linarith
  rw [J]
  have K:=hs
  rw [dist_eq_norm,norm_sub_rev,Real.norm_eq_abs] at K
  exact (le_abs_self _).trans_lt K

theorem actual_uniform_wave_recurrence(w ω:I→ℝ)(P:∀i,0≤w i)(S:Summable w)
    {ε:ℝ}(E:0<ε)(L:ℝ):∃T:ℝ,L≤T∧0<T∧∀t,‖waveSum w ω (t+T)-waveSum w ω t‖<ε:=by
  classical
  obtain ⟨s,hs⟩:=finite_tail w S (show 0<ε/4 by positivity)
  have A:0≤∑'i,w i:=tsum_nonneg P
  let δ:ℝ:=ε/(2*((∑'i,w i)+1))
  have D:0<δ:=by unfold δ;positivity
  obtain ⟨T,TL,TP,H⟩:=actual_finite_phase_recurrence (fun i:s=>ω i.val) D L
  refine ⟨T,TL,TP,?_⟩
  intro t
  have B(u:ℝ):Summable (fun i=>‖waveCell w ω i u‖):=by simp_rw [waveCell_norm w ω P];exact S
  have C:Summable (fun i=>‖waveCell w ω i (t+T)-waveCell w ω i t‖):=
    (S.mul_left 2).of_nonneg_of_le (fun _=>norm_nonneg _) (fun i=>waveCell_diff_bound w ω P i t T)
  unfold waveSum
  rw [←(B (t+T)).of_norm.tsum_sub (B t).of_norm,
    ←C.of_norm.sum_add_tsum_compl (s:=s)]
  apply (norm_add_le _ _).trans_lt
  have J:‖∑i∈s,(waveCell w ω i (t+T)-waveCell w ω i t)‖≤δ*(∑'i,w i):=by
    calc
      _≤∑i∈s,‖waveCell w ω i (t+T)-waveCell w ω i t‖:=norm_sum_le _ _
      _≤∑i∈s,w i*δ:=by
        apply sum_le_sum
        intro i hi
        rw [waveCell_diff_norm w ω P]
        exact mul_le_mul_of_nonneg_left (H ⟨i,hi⟩).le (P i)
      _≤δ*(∑'i,w i):=by
        rw [←sum_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (S.sum_le_tsum _ (fun i _=>P i)) D.le
  have J':δ*(∑'i,w i)<ε/2:=by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (show 0<2*((∑'i,w i)+1) by positivity)]
    nlinarith
  have K:‖∑'i:(sᶜ:Set I),(waveCell w ω i (t+T)-waveCell w ω i t)‖≤
      2*(∑'i:(sᶜ:Set I),w i):=by
    apply (norm_tsum_le_tsum_norm (C.subtype _)).trans
    rw [←tsum_mul_left]
    exact (C.subtype _).tsum_le_tsum (fun i=>waveCell_diff_bound w ω P i t T) ((S.mul_left 2).subtype _)
  linarith

#print axioms actual_uniform_wave_recurrence
end AdS5CFT4.SUSY.ThermalLehmann
