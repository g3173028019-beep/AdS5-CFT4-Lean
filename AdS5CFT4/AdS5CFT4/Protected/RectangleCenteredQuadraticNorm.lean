import AdS5CFT4.Protected.RectangleCenteredQuadraticSlater
/-! The true centered light field on the original eigenvalue packet.
The rectangular heavy determinant remains the original U(N) state,
not its SU(N) projection. All overlaps below use the actual
N-particle Gaussian Slater measure. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangleWinding.Centered
open Matrix Finset MeasureTheory AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open scoped Classical ComplexConjugate

def centeredTrace(n:ℕ)(z:Fin (n+2)→ℂ):ℂ:=
 ∑i:Fin (n+2),(z i-levelTrace 1 z/((n:ℂ)+2))^2

theorem actual_center(n:ℕ)(z:Fin (n+2)→ℂ):
 centeredTrace n z=levelTrace 2 z-(levelTrace 1 z)^2/((n:ℂ)+2):=by
 unfold centeredTrace
 let c:=levelTrace 1 z/((n:ℂ)+2)
 have E(i:Fin (n+2)):(z i-c)^2=z i^2-(2*c)*z i+c^2:=by ring
 change (∑ i:Fin (n+2),(z i-c)^2)=_
 rw [show (∑ i:Fin (n+2),(z i-c)^2)=(∑ i:Fin (n+2),(z i^2-(2*c)*z i+c^2)) from sum_congr rfl (fun i _=>E i),sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const]
 simp only [Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
 have S:(∑i:Fin (n+2),z i)=levelTrace 1 z:=by simp [levelTrace]
 rw [S]
 change levelTrace 2 z-2*c*levelTrace 1 z+((n:ℂ)+2)*c^2=_
 unfold c
 field_simp [show (n:ℂ)+2≠0 by exact_mod_cast (show (n:ℝ)+2≠0 by positivity)] <;>ring

def coeffA(n:ℕ):ℝ:=1-1/((n:ℝ)+2)
def coeffB(n:ℕ):ℝ:=1+1/((n:ℝ)+2)
def centerWave(n K:ℕ)(z:Fin (n+2)→ℂ):ℂ:=centeredTrace n z*slater (occupied K) z

theorem center_expansion(n K:ℕ)(z:Fin (n+2)→ℂ):
 centerWave n K z=(coeffA n:ℂ)*A n K z+(coeffB n:ℂ)*B n K z:=by
 rw [centerWave,actual_center,sub_mul,two_single]
 rw [show (levelTrace 1 z)^2/((n:ℂ)+2)*slater (occupied K) z=
   ((levelTrace 1 z)^2*slater (occupied K) z)/((n:ℂ)+2) by ring,two_double]
 unfold coeffA coeffB
 push_cast;ring

lemma top_allowed(n:ℕ):allowed 2 (top n):=by unfold allowed top;simp
lemma second_allowed(n:ℕ):allowed 2 (second n):=by unfold allowed second;simp

lemma A_norm(n K:ℕ):
 (∫z,conj (A n K z)*A n K z ∂ensemble (Fin (n+2)))=
 seaMetric (n+2) K*(((n:ℂ)+2+K)*((n:ℂ)+3+K)):=by
 unfold A
 rw [true_allowed_norm _ _ _ (top_allowed n),rising_two]
 simp only [top,Nat.cast_add,Nat.cast_one]
 push_cast;ring

lemma B_norm(n K:ℕ):
 (∫z,conj (B n K z)*B n K z ∂ensemble (Fin (n+2)))=
 seaMetric (n+2) K*(((n:ℂ)+2+K)*((n:ℂ)+1+K)):=by
 unfold B
 rw [true_allowed_norm _ _ _ (second_allowed n),rising_two]
 simp only [second,Nat.cast_add,Nat.cast_one]
 ring

lemma AB_zero(n K:ℕ):
 (∫z,conj (A n K z)*B n K z ∂ensemble (Fin (n+2)))=0:=
 true_distinct_overlap K 2 (by decide) (top n) (second n) (top_ne n) (top_allowed n)
lemma BA_zero(n K:ℕ):
 (∫z,conj (B n K z)*A n K z ∂ensemble (Fin (n+2)))=0:=
 true_distinct_overlap K 2 (by decide) (second n) (top n) (top_ne n).symm (second_allowed n)

def measuredCentered(n K:ℕ):ℂ:=
 (∫z,conj (centerWave n K z)*centerWave n K z ∂ensemble (Fin (n+2)))/seaMetric (n+2) K

theorem actual_centered_pair(n K:ℕ):
 measuredCentered n K=
 2*((n:ℂ)+2+K)^2*(1+1/((n:ℂ)+2)^2)-4*((n:ℂ)+2+K)/((n:ℂ)+2):=by
 unfold measuredCentered
 simp_rw [center_expansion,map_add,map_mul,Complex.conj_ofReal]
 have E(z:Fin (n+2)→ℂ):
  ((coeffA n:ℂ)*conj (A n K z)+(coeffB n:ℂ)*conj (B n K z))*
   ((coeffA n:ℂ)*A n K z+(coeffB n:ℂ)*B n K z)=
   (coeffA n:ℂ)^2*(conj (A n K z)*A n K z)+
   ((coeffA n:ℂ)*(coeffB n:ℂ))*(conj (A n K z)*B n K z)+
   ((coeffB n:ℂ)*(coeffA n:ℂ))*(conj (B n K z)*A n K z)+
   (coeffB n:ℂ)^2*(conj (B n K z)*B n K z):=by ring
 simp_rw [E]
 have AA:Integrable (fun z=>conj (A n K z)*A n K z) (ensemble (Fin (n+2))) := overlap_integrable _ _
 have BB:Integrable (fun z=>conj (B n K z)*B n K z) (ensemble (Fin (n+2))) := overlap_integrable _ _
 have AB:Integrable (fun z=>conj (A n K z)*B n K z) (ensemble (Fin (n+2))) := overlap_integrable _ _
 have BA:Integrable (fun z=>conj (B n K z)*A n K z) (ensemble (Fin (n+2))) := overlap_integrable _ _
 have I1:=AA.const_mul ((coeffA n:ℂ)^2)
 have I2:=AB.const_mul ((coeffA n:ℂ)*(coeffB n:ℂ))
 have I3:=BA.const_mul ((coeffB n:ℂ)*(coeffA n:ℂ))
 have I4:=BB.const_mul ((coeffB n:ℂ)^2)
 have T1:=integral_add (((I1.add I2).add I3)) I4
 have T2:=integral_add (I1.add I2) I3
 have T3:=integral_add I1 I2
 simp only [Pi.add_apply] at T1 T2 T3
 rw [T1,T2,T3]
 simp only [integral_const_mul,A_norm,B_norm,AB_zero,BA_zero,mul_zero,add_zero]
 unfold coeffA coeffB
 push_cast
 field_simp [seaMetric_ne (n+2) K,show (n:ℂ)+2≠0 by exact_mod_cast (show (n:ℝ)+2≠0 by positivity)] <;>ring

theorem actual_rank_shift_difference(n K:ℕ):
 measuredCentered n K-2*(((n:ℂ)+2+K)^2-1)=2*(K:ℂ)^2/((n:ℂ)+2)^2:=by
 rw [actual_centered_pair]
 field_simp [show (n:ℂ)+2≠0 by exact_mod_cast (show (n:ℝ)+2≠0 by positivity)] <;>ring

#print axioms actual_center
#print axioms actual_centered_pair
#print axioms actual_rank_shift_difference
end AdS5CFT4.Protected.RectangleWinding.Centered
