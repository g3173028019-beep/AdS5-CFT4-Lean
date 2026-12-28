import AdS5CFT4.Localization.GapBorelJacobiExact
import AdS5CFT4.Localization.GapBorelVertical
import AdS5CFT4.Localization.GapBorelMassExact
import AdS5CFT4.Localization.GapBorelReciprocalExact
import AdS5CFT4.Localization.GapBorelZeroMoment
import AdS5CFT4.Localization.DGWRankInversion
/-! # Exact all-rank Gaussian perturbative dictionary with the original Jacobi kernel
The independently derived finite kernel equality identifies the complete
actual finite-SU(N) perturbative mass-Laplacian observable with the original
Jacobi Borel vertical orbit for any positive coupling. It transfers both
the true measured mass identities and the original pointwise inversion.
All-instanton Young-diagram enumeration and the nonperturbative horizontal
mode equality beyond selected rank remain distinct physical gaps.
-/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.GapRank
open GapBorel JointHermite MassKernel

theorem jacobiV(n:ℕ)(u:ℝ):generatedV n u=DGWRankBorelDictionary.V (n+2) u:=by
  unfold generatedV DGWRankBorelDictionary.V
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  dsimp only []
  rw [all_rank_Jacobi n T.out]

theorem actual_vertical_Jacobi(n:ℕ){y:ℝ}(Y:0<y):
    measuredJ n (1/(2*sqrt (π*y)))=DGWRankBorelDictionary.vertical (n+2) y:=by
  rw [generated_vertical n Y,DGWRankBorelDictionary.vertical]
  simp_rw [jacobiV]

theorem actual_vertical_absolute(n:ℕ){y:ℝ}(Y:0<y):
    Summable (fun j↦|DGWRankBorelDictionary.V (n+2) ((p j)^2*(π*y))|):=by
  simpa only [jacobiV] using generated_vertical_absolute n (mul_pos pi_pos Y)

theorem generated_inversion(n:ℕ){t:ℝ}(T:0<t):
    generatedB n t=generatedB n (1/t)/t:=by
  rw [all_rank_Jacobi n T,all_rank_Jacobi n (by positivity:0<1/t)]
  exact DGWRankInversion.inversion (by omega) T

theorem jacobi_mass_exact(n:ℕ):
    (∫t in Ioi (0:ℝ),jacB (n+2) t)=(n+2:ℝ)*(n+1)/4:=by
  rw [←generated_mass_exact n]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  exact (all_rank_Jacobi n T.out).symm

theorem jacobi_recip_exact(n:ℕ):
    (∫t in Ioi (0:ℝ),jacB (n+2) t/t)=(n+2:ℝ)*(n+1)/4:=by
  rw [←generated_recip_mass n]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  dsimp only []
  rw [all_rank_Jacobi n T.out]

theorem jacobi_half_zero(n:ℕ):
    (∫t in Ioi (0:ℝ),jacB (n+2) t/sqrt t)=0:=by
  conv_rhs => rw [←actual_half_zero n]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t T
  dsimp only []
  rw [all_rank_Jacobi n T.out]

#print axioms actual_vertical_Jacobi
#print axioms generated_inversion
#print axioms jacobi_mass_exact
#print axioms jacobi_recip_exact
#print axioms jacobi_half_zero
end AdS5CFT4.Localization.GapRank
