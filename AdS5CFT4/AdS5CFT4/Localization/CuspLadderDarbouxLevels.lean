import AdS5CFT4.Localization.CuspLadderDarbouxRaise
/-! Existence of every allowed negative level by actual raising from
the positive decaying ground at the reduced parameter. The n-step
wave is nonzero by the first-order identities; its true derivative
and square norm are integrable at all finite n. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.LadderSpectrum
open AdS5CFT4.Perturbative.CuspLadder

theorem raised_levels(u:ℝ)(U:0 < u)(n:ℕ):
    ∃ F:Wave (u+(n:ℝ)) (-(u^2/4)),F.Nonzero:=by
  induction n with
  | zero =>
      rw [show u+((0:ℕ):ℝ)=u by simp]
      exact ⟨groundWave u U,groundWave_nonzero u U⟩
  | succ n ih =>
      obtain ⟨F,H⟩:=ih
      have N:0 ≤ (n:ℝ):=Nat.cast_nonneg _
      have V:0 ≤ u+(n:ℝ)+1:=by linarith
      have E:0 < -(u^2/4)+(u+(n:ℝ)+1)^2/4:=by
        have T:=mul_pos (show 0 < (n:ℝ)+1 by positivity) (show 0 < 2*u+(n:ℝ)+1 by positivity)
        nlinarith only [T]
      have J:(raiseWave V F).Nonzero:=raise_nonzero V F H E.ne'
      have R:∃ G:Wave (u+(n:ℝ)+1) (-(u^2/4)),G.Nonzero:=⟨raiseWave V F,J⟩
      rw [show u+((n+1:ℕ):ℝ)=u+(n:ℝ)+1 by push_cast;ring]
      exact R

theorem actual_each_level(v:ℝ)(n:ℕ)(V:(n:ℝ) < v):
    ∃ F:Wave v (-((v-(n:ℝ))^2/4)),F.Nonzero:=by
  have H:=raised_levels (v-(n:ℝ)) (sub_pos.mpr V) n
  rw [sub_add_cancel] at H
  exact H

#print axioms actual_each_level
end AdS5CFT4.Localization.LadderSpectrum
