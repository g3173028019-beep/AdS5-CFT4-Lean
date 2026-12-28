import AdS5CFT4.Localization.CuspLadderDarbouxLower
import AdS5CFT4.Localization.CuspLadderDarbouxLevels
import AdS5CFT4.Localization.CuspLadderDarbouxEnergy
/-! Complete negative point spectrum of the genuine zero-angle
differential problem, Eq.(46) of arXiv:1203.1019. The downward
induction ends in a repulsive potential with a true nonnegative
quadratic energy. The existence direction uses actual raised waves.
No claim concerning continuum scattering completeness. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.LadderSpectrum
open AdS5CFT4.Perturbative.CuspLadder

lemma negative_complete_aux(n:ℕ){v E:ℝ}(B:v ≤ (n:ℝ))(L:-1 < v)(N:E < 0)
    (F:Wave v E)(X:F.Nonzero):
    ∃ m:ℕ,(m:ℝ) < v ∧ E= -((v-(m:ℝ))^2/4):=by
  induction n generalizing v E with
  | zero =>
      have R:v ≤ 0:=by exact_mod_cast B
      exact False.elim (repulsive_no_negative L.le R N F X)
  | succ n ih =>
      by_cases Q:v ≤ 0
      · exact False.elim (repulsive_no_negative L.le Q N F X)
      have V:0 < v:=lt_of_not_ge Q
      by_cases Y:(lowerWave V.le F).Nonzero
      · have B':v-1 ≤ (n:ℝ):=by rw [Nat.cast_succ] at B;linarith
        have L':-1 < v-1:=by linarith
        obtain ⟨m,M,EE⟩:=ih B' L' N (lowerWave V.le F) Y
        refine ⟨m+1,?_,?_⟩
        · rw [Nat.cast_succ];linarith
        · rw [EE,Nat.cast_succ]
          ring
      · refine ⟨0,by simpa using V,?_⟩
        simpa only [Nat.cast_zero,sub_zero] using lower_zero_energy V.le F X Y

theorem actual_negative_complete{v E:ℝ}(V:0 < v)(N:E < 0)
    (F:Wave v E)(X:F.Nonzero):
    ∃ m:ℕ,(m:ℝ) < v ∧ E= -((v-(m:ℝ))^2/4):=by
  obtain ⟨n,B⟩:=exists_nat_gt v
  exact negative_complete_aux n B.le (by linarith) N F X

theorem actual_negative_spectrum(v E:ℝ)(V:0 < v):
    (E < 0 ∧ ∃ F:Wave v E,F.Nonzero) ↔
      ∃ n:ℕ,(n:ℝ) < v ∧ E= -((v-(n:ℝ))^2/4):=by
  constructor
  · rintro ⟨N,F,X⟩
    exact actual_negative_complete V N F X
  · rintro ⟨n,N,rfl⟩
    exact ⟨neg_lt_zero.mpr (div_pos (sq_pos_of_pos (sub_pos.mpr N)) (by norm_num)),actual_each_level v n N⟩

theorem actual_physical_negative_modes(κ E:ℝ)(K:0 < κ):
    (E < 0 ∧ ∃ F:Wave (nu κ) E,F.Nonzero) ↔
      ∃ n:ℕ,(n:ℝ) < nu κ ∧ E= -((nu κ-(n:ℝ))^2/4):=
  actual_negative_spectrum _ _ (nu_pos κ K)

#print axioms actual_negative_spectrum
#print axioms actual_physical_negative_modes
end AdS5CFT4.Localization.LadderSpectrum
