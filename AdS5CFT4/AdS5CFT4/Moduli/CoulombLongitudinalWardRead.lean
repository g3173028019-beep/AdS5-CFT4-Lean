import AdS5CFT4.Moduli.CoulombLongitudinalKinematics
import AdS5CFT4.Moduli.CoulombTenOrderedTree
/-! Exact longitudinal-to-Goldstone relation in the selected
stripped tree amplitude, from the genuine full momentum Ward
cancellation and an independently checked Lorentz polarization.
A small external polarization residual is not by itself a
uniform bound on all amplitudes or an all-order equivalence theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal
open Gauge ScalarPhoton Real

theorem exact_ordered_longitudinal_Ward {N:ℕ}(x:Positions N)(a b:Fin N)
    (m E k:ℝ)(Q R S v w z:Cov10)
    (hcons:fullMomentum x a b (massiveP E k)+Q+R+S=0)
    (P0:dot10 (fullMomentum x a b (massiveP E k)) (fullMomentum x a b (massiveP E k))=0)
    (Q0:dot10 Q Q=0)(R0:dot10 R R=0)(S0:dot10 S S=0)
    (Qv:dot10 Q v=0)(Rw:dot10 R w=0)(Sz:dot10 S z=0)
    (sn:summedMomentum (fullMomentum x a b (massiveP E k)) Q≠0)(tn:summedMomentum Q R≠0):
    let P:=fullMomentum x a b (massiveP E k)
    orderedTree P Q R S (embeddingLong m E k) v w z+
      orderedTree P Q R S (goldAxis x a b m) v w z=
        residualScale m E k*orderedTree P Q R S residualNull v w z:=by
  dsimp only
  let P:=fullMomentum x a b (massiveP E k)
  have H:orderedTree P Q R S P v w z=0:=
    actual_ordered_tree_Ward _ _ _ _ _ _ _ hcons P0 Q0 R0 S0 Qv Rw Sz sn tn
  rw [exact_long_gold_decomposition x a b m E k]
  change orderedTree P Q R S ((1/m) • P-goldAxis x a b m+residualScale m E k • residualNull) v w z+
    orderedTree P Q R S (goldAxis x a b m) v w z=_
  rw [sub_eq_add_neg,orderedTree_first_linear,orderedTree_first_linear,
    show -(goldAxis x a b m)=(-1:ℝ) • goldAxis x a b m by simp,
    orderedTree_first_smul,orderedTree_first_smul,orderedTree_first_smul,H]
  ring

theorem exact_residual_amplitude_bound {m E k A:ℝ}(mp:0<m)(Ep:0<E)(kp:0≤k)
    (shell:E^2-k^2=m^2):
    |residualScale m E k*A|≤m/E*|A|:=by
  rw [abs_mul,abs_of_nonneg (residual_scale_bound mp Ep kp shell).1]
  exact mul_le_mul_of_nonneg_right (residual_scale_bound mp Ep kp shell).2 (abs_nonneg _)

#print axioms exact_ordered_longitudinal_Ward
#print axioms exact_residual_amplitude_bound
end AdS5CFT4.Moduli.CoulombLongitudinal
