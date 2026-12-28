import AdS5CFT4.Localization.GapBorelReciprocalMass
import AdS5CFT4.Localization.GapBorelMassExact
/-! # Exact reciprocal mass and the genuine finite-rank gap normalization
The rising (1/2)_h factor is precisely the actual even moment of
the variance-two Gaussian in the literal finite Hermite gap
coefficient sum. Both Borel masses agree for all ranks; this is a
necessary condition of inversion, not a proof of the full rational
function inversion or of arbitrary-rank Jacobi equality.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal
namespace AdS5CFT4.Localization.GapBorel
open JointHermite

theorem plusMass_gaussian(h:ℕ):(4:ℝ)^h*plusMass h=G h:=by
  induction h with
  | zero=>norm_num [plusMass,G]
  | succ h ih=>
    rw [pow_succ,plusMass,G_recur]
    push_cast
    linear_combination (4*(h:ℝ)+2)*ih

theorem generated_recip_mass(n:ℕ):
    (∫t in Ioi (0:ℝ),generatedB n t/t)=(n+2:ℝ)*(n+1)/4:=by
  rw [generated_recip_mass_iter]
  have E:(∑h∈indices n,c n h*plusMass h)=
      ∫z:ℝ,gapWeight n z ∂gaussianReal 0 2:=by
    unfold indices c
    simp_rw [mul_assoc,plusMass_gaussian,G,←integral_const_mul]
    rw [←integral_finsetSum _ (fun h _↦(DGWThreeGap.power_integrable 2 (2*h)).const_mul _)]
    simp_rw [←actual_even]
  rw [E]
  have M:=gap_mass n
  simp only [gapMoment,pow_zero,one_mul] at M
  rw [M]
  ring

theorem reciprocal_mass_equality(n:ℕ):
    (∫t in Ioi (0:ℝ),generatedB n t/t)=∫t in Ioi (0:ℝ),generatedB n t:=by
  rw [generated_recip_mass,generated_mass_exact]
#print axioms generated_recip_mass
#print axioms reciprocal_mass_equality
end AdS5CFT4.Localization.GapBorel
