import AdS5CFT4.Moduli.LLMQuantumSlopeBound
/-! Plane coordinate units of the genuine finite-rank coherent
projector: t=|w|²/(2δ), so physical radial coordinate R is √(2δ)r.
No finite-N Husimi symbol with two separated filling fractions can
realize a discontinuous transition across this microscopic scale. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Slope
open Real

def physical(S:Finset ℕ)(δ R:ℝ):ℝ:=actualRadial S (R/sqrt (2*δ))

theorem physical_width(S:Finset ℕ){δ R Q:ℝ}(dp:0<δ)(rq:R≤Q):
    sqrt (2*δ)*|physical S δ Q-physical S δ R|≤Q-R:=by
  have s:0<sqrt (2*δ):=by positivity
  have H:=finite_rank_width S (div_le_div_of_nonneg_right rq s.le)
  unfold physical
  calc
    _≤sqrt (2*δ)*(Q/sqrt (2*δ)-R/sqrt (2*δ)):=
      mul_le_mul_of_nonneg_left H s.le
    _=Q-R:=by field_simp [s.ne']

/-- A genuine difference of filling fractions gives a lower bound
on the physical transition distance. Independent of N, ring count,
or a guessed fitted transition profile. -/
theorem transition_distance(S:Finset ℕ){δ R Q α β:ℝ}(dp:0<δ)(rq:R≤Q)
    (low:physical S δ R≤α)(high:β≤physical S δ Q)(gap:α≤β):
    sqrt (2*δ)*(β-α)≤Q-R:=by
  apply le_trans ?_ (physical_width S dp rq)
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  exact (by linarith :β-α≤physical S δ Q-physical S δ R).trans (le_abs_self _)

theorem edge_10_to_90(S:Finset ℕ){δ R Q:ℝ}(dp:0<δ)(rq:R≤Q)
    (low:physical S δ R≤1/10)(high:9/10≤physical S δ Q):
    (4/5)*sqrt (2*δ)≤Q-R:=by
  convert transition_distance S dp rq low high (by norm_num: (1:ℝ)/10≤9/10) using 1
  ring

#print axioms physical_width
#print axioms edge_10_to_90
end AdS5CFT4.Moduli.LLM.Slope
