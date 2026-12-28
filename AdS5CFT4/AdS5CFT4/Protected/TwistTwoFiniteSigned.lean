import AdS5CFT4.Protected.TwistTwoFiniteWeights
/-! Independent signed finite spin sum. The explicit rational
telescoper D is checked directly from the four elementary weight
and harmonic recurrences, not imported from the conjectured
structure-constant formula. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset

def signedTel(m j:ℕ):ℝ:=
 tWeight m j*(((j:ℝ)/m)*(harmonic2 j+2*lWeight m j*harmonic1 j)
   -((m:ℝ)-j)/(m:ℝ)^2*(lWeight m j+harmonic1 j)
   -((m:ℝ)-j)/(m:ℝ)^3)

lemma signed_tel_step(m j:ℕ)(hm:0 < m):
 finiteAtom m j=signedTel m j+signedTel m (j+1):=by
 unfold finiteAtom wDiff wSlope signedTel
 rw [t_next,l_next,harmonic1_next,harmonic2_next]
 push_cast
 have M:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
 have A:(m:ℝ)+j+1≠0:=by positivity
 have B:(j:ℝ)+1≠0:=by positivity
 field_simp [M,A,B]
 ring

lemma alternating_tel(f:ℕ→ℝ)(m:ℕ):
 (∑j∈range (m+1),(-1:ℝ)^j*(f j+f (j+1)))=f 0+(-1:ℝ)^m*f (m+1):=by
 induction m with
 | zero=>simp
 | succ m ih=>
   rw [sum_range_succ,ih,pow_succ]
   ring

theorem actual_signed_finite(m:ℕ)(hm:0 < m):
 (∑j∈range (m+1),(-1:ℝ)^j*finiteAtom m j)= -1/(m:ℝ)^2:=by
 simp_rw [signed_tel_step m _ hm]
 rw [alternating_tel]
 have T:signedTel m (m+1)=0:=by simp [signedTel,t_above m (m+1) (by omega)]
 rw [T,mul_zero,add_zero]
 simp [signedTel,harmonic1,harmonic2]
 have M:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
 field_simp [M]

#print axioms actual_signed_finite
end AdS5CFT4.Protected.HighSpin.FiniteOPE
