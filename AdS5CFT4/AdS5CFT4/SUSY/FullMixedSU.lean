import AdS5CFT4.SUSY.FullMixedCenter
import AdS5CFT4.SUSY.FullMixedGaussWord
/-! Exact full finite-rank SU projection of the measured
four-leg interaction, including both creator and
annihilator legs, without choosing trace coordinates. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (color)
def Hsu{K L N:ℕ}(h:LPair K L→LPair K L→ℂ):Op K L N:=
 ∑u:LPair K L,∑v:LPair K L,((-1/(2*(N:ℂ))) * h u v) • contract color
   (projectedMode (1/(N:ℂ)) (Cmat u.1)) (projectedMode (1/(N:ℂ)) (Cmat u.2))
   (projectedMode (1/(N:ℂ)) (Amat v.1)) (projectedMode (1/(N:ℂ)) (Amat v.2))
theorem actual_SU_source{K L N:ℕ}(h:LPair K L→LPair K L→ℂ):Hsu (N:=N) h=H h:=by
 unfold Hsu
 simp_rw [true_center_contract]
 exact (by_letters h).symm
theorem SU_Hermitian{K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(hh:spinHerm h):
 Adj (Hsu (N:=N) h) (Hsu h):=by
 rw [actual_SU_source]
 exact actual_H_adjoint h hh
#print axioms actual_SU_source
#print axioms SU_Hermitian
end AdS5CFT4.SUSY.FullMixed
