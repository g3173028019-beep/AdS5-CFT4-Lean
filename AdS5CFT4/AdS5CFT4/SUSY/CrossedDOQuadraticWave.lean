import AdS5CFT4.SUSY.CrossedDODoubleTracePhase
import AdS5CFT4.SUSY.RecombineParameterContinuity
/-! The actual crossed wave, not just its phase, has the quadratic
small-anomalous-dimension dDisc limit at separated positive cross
ratios. Reuse the earlier genuine Gauss parameter-continuity theorem
via equality of the two literal seed reads. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Filter Set MarginalSpin PositiveLightcone
open scoped Topology

lemma actual_seed_chart_param_cont(h z:ℝ)(H:0<h)(Z:z∈UnitOpen):
    ContinuousAt (lcRealSeed · z) h:=by
  have L:=PositiveBlock.seed_cont_param H Z.1 Z.2
  have E:(PositiveBlock.realSeed · z)=ᶠ[𝓝 h](lcRealSeed · z):=by
    filter_upwards [Ioi_mem_nhds H] with t ht
    have T:0<t:=ht
    apply Complex.ofReal_injective
    unfold PositiveBlock.realSeed
    rw [PositiveBlock.real_seed T Z.1.le Z.2,actual_lc_seed t z T Z]
  exact L.congr E

theorem actual_crossed_real_param_cont(δ h:ℝ)(l:ℕ)(a r:ℝ)(H:0<h)(P:r∈UnitOpen)(A:a∈UnitOpen):
    ContinuousAt (fun t=>crossedReal δ t l a r) h:=by
  have G:0<h+(l+1:ℕ):=by positivity
  have U:=actual_seed_chart_param_cont h r H P
  have V:=actual_seed_chart_param_cont h a H A
  have T:ContinuousAt (fun t:ℝ=>t+(l+1:ℕ)) h:=by fun_prop
  have X:=ContinuousAt.comp' (f:=fun t:ℝ=>t+(l+1:ℕ)) (actual_seed_chart_param_cont _ r G P) T
  have Y:=ContinuousAt.comp' (f:=fun t:ℝ=>t+(l+1:ℕ)) (actual_seed_chart_param_cont _ a G A) T
  unfold crossedReal lcRealWave
  exact continuousAt_const.mul (continuousAt_const.mul ((U.mul Y).sub (X.mul V)))

theorem actual_double_trace_wave_quadratic(δ:ℝ)(l n:ℕ)(a r:ℝ)
    (H:0<δ+(n:ℝ)-1)(P:r∈UnitOpen)(A:a∈UnitOpen)(RA:r<a):
    Tendsto (fun γ:ℝ=>(physicalDDisc δ (doubleTraceDim δ l n γ) l a r).re/γ^2)
      (𝓝[≠] (0:ℝ)) (𝓝 ((π^2/2)*crossedReal δ (δ+(n:ℝ)-1) l a r)):=by
  have C:ContinuousAt (fun γ:ℝ=>δ+(n:ℝ)-1+γ/2) 0:=by fun_prop
  have E:ContinuousAt (fun γ:ℝ=>crossedReal δ (δ+(n:ℝ)-1+γ/2) l a r) 0:=by
    have L:ContinuousAt (fun t=>crossedReal δ t l a r) ((fun γ:ℝ=>δ+(n:ℝ)-1+γ/2) 0):=by
      rw [show (fun γ:ℝ=>δ+(n:ℝ)-1+γ/2) 0=δ+(n:ℝ)-1 by ring]
      exact actual_crossed_real_param_cont δ _ l a r H P A
    exact ContinuousAt.comp' (f:=fun γ:ℝ=>δ+(n:ℝ)-1+γ/2) (g:=fun t:ℝ=>crossedReal δ t l a r) L C
  have F:Tendsto (fun γ:ℝ=>crossedReal δ (δ+(n:ℝ)-1+γ/2) l a r) (𝓝[≠] (0:ℝ))
      (𝓝 (crossedReal δ (δ+(n:ℝ)-1) l a r)):=by
    have J:=E.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ)≤𝓝 0)
    change Tendsto _ _ (𝓝 (crossedReal δ (δ+(n:ℝ)-1+0/2) l a r)) at J
    rw [show (δ+(n:ℝ)-1+0/2)=δ+(n:ℝ)-1 by ring] at J
    exact J
  have L:=(actual_double_trace_phase_quadratic δ l n).mul F
  apply L.congr'
  have J0:∀ᶠ γ:ℝ in 𝓝 (0:ℝ),0<δ+(n:ℝ)-1+γ/2:=
    continuousAt_const.eventually_lt C (by simpa using H)
  have J:∀ᶠ γ:ℝ in 𝓝[≠] (0:ℝ),0<δ+(n:ℝ)-1+γ/2:=J0.filter_mono nhdsWithin_le_nhds
  -- Use positivity of the affine low half-weight on the regular patch.
  filter_upwards [J] with γ hγ
  have U:(l:ℝ)+2<doubleTraceDim δ l n γ:=by unfold doubleTraceDim;linarith
  rw [actual_phys_dDisc_real δ _ l a r U P A RA,Complex.ofReal_re,actual_double_trace_low]
  ring

#print axioms actual_seed_chart_param_cont
#print axioms actual_double_trace_wave_quadratic
end AdS5CFT4.SUSY.CrossedDO
