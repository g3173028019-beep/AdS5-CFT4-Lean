import AdS5CFT4.Perturbative.QSCKonishiAdaptiveGlobal
import AdS5CFT4.Perturbative.QSCKonishiPairNormalize
import AdS5CFT4.Perturbative.QSCEvenAsymptoticCanonical

/-! True adaptive finite-transfer pairing at arbitrary charge, including
the integer resonances. The original symplectic transfer transports
the actual seed bilinear exactly; no analytically continued weak-window
pairing or amplified approximation is imposed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem adaptive_finite_pair_limit {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)(D:4<d)(Q:ChargeCap d q)
    (R:r=(fun w=>chiAction (p w)))(z:ℂ)(Z:High B.radius z):
    Tendsto (fun n=>sympPair (S.full (rising z n))) atTop (𝓝 (sympPair (S.adaptiveQ z))):=by
  have N:∀w,r w⬝ᵥp w=0:=by rw [R];exact fun _=>chiAction_null _
  have H:=adaptive_finite_limit S B D Q N z Z
  have A:=sympPair_continuous.continuousAt.tendsto.comp H
  apply A.congr
  intro n
  change sympPair (zChain (physicalPChart p) (physicalRChart r) z n*S.full (rising z n))=_
  have C:physicalRChart r=(fun w=>chiAction (physicalPChart p w)):=by
    rw [R]
    funext w
    exact (chiAction_physical_chart p w).symm
  rw [C]
  exact symplectic_conjugate _ _ (physical_chain_symplectic _ _ _)

theorem adaptive_pair_entry_limit {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)(D:4<d)(Q:ChargeCap d q)
    (R:r=(fun w=>chiAction (p w)))(z:ℂ)(Z:High B.radius z)(i j:Fin 4):
    Tendsto (amplified (rising z) (kinHReal d i+kinHReal d j-1)
      (fun w=>sympPair (S.matrix w) i j)) atTop (𝓝 (sympPair (S.adaptiveQ z) i j)):=by
  have H:=adaptive_finite_pair_limit S B D Q R z Z
  have A:Continuous (fun M:Mat4=>M i j):=(continuous_apply j).comp (continuous_apply i)
  have T:=A.continuousAt.tendsto.comp H
  apply T.congr
  intro n
  exact seed_pair_power_entry S _ (high_nonzero _ _ (high_rising _ _ Z n)) i j

theorem adaptive_high_pair_common {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)(D:4<d)(Q:ChargeCap d q)
    (R:r=(fun w=>chiAction (p w)))(z w:ℂ)(Z:High B.radius z)(W:High B.radius w)(i j:Fin 4):
    sympPair (S.adaptiveQ z) i j=sympPair (S.adaptiveQ w) i j:=
  even_limit_common (rising z) (rising w)
    (fun n=>high_nonzero _ _ (high_rising _ _ Z n)) (fun n=>high_nonzero _ _ (high_rising _ _ W n))
    (vertical_inverse_tendsto z B.radius Z) (vertical_inverse_tendsto w B.radius W)
    _ _ (seed_pair_analytic S i j) (seed_pair_even S i j) _ _
      (adaptive_pair_entry_limit S B D Q R z Z i j) (adaptive_pair_entry_limit S B D Q R w W i j)

theorem adaptive_pair_nonresonant_zero {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)(D:4<d)(Q:ChargeCap d q)
    (R:r=(fun w=>chiAction (p w)))(z:ℂ)(Z:High B.radius z)(i j:Fin 4)
    (N:∀k:ℕ,kinHReal d i+kinHReal d j-1≠2*(k:ℝ)):
    sympPair (S.adaptiveQ z) i j=0:=
  even_limit_nonresonant (rising z) (fun n=>high_nonzero _ _ (high_rising _ _ Z n))
    (vertical_inverse_tendsto z B.radius Z) _ N _ (seed_pair_analytic S i j) (seed_pair_even S i j) _
    (adaptive_pair_entry_limit S B D Q R z Z i j)

theorem adaptive_pair_zero_leading {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)(D:4<d)(Q:ChargeCap d q)
    (R:r=(fun w=>chiAction (p w)))(z:ℂ)(Z:High B.radius z)(i j:Fin 4)
    (N:kinHReal d i+kinHReal d j-1=0):
    sympPair (S.adaptiveQ z) i j=sympPair (kinLeading (p 0) d) i j:=by
  have H:=adaptive_pair_entry_limit S B D Q R z Z i j
  rw [N] at H
  exact (tendsto_nhds_unique H
    (zero_amplified_limit (rising z) (vertical_inverse_tendsto z B.radius Z) _
      (seed_pair_analytic S i j).continuousAt)).trans (by rw [S.leading])

theorem adaptive_pair_even_resonance_jet {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)(D:4<d)(Q:ChargeCap d q)
    (R:r=(fun w=>chiAction (p w)))(z:ℂ)(Z:High B.radius z)(k:ℕ)(E:d=2*(k:ℝ)):
    ∃h:ℂ→ℂ,AnalyticAt ℂ h 0∧Function.Even h∧
        (∀w,sympPair (S.matrix w) 0 1=w^(2*k)*h w)∧
          sympPair (S.adaptiveQ z) 0 1=h 0:=by
  apply even_limit_exact_resonance (rising z) (fun n=>high_nonzero _ _ (high_rising _ _ Z n))
    (vertical_inverse_tendsto z B.radius Z) k _ (seed_pair_analytic S 0 1) (seed_pair_even S 0 1)
  have L:=adaptive_pair_entry_limit S B D Q R z Z 0 1
  rw [show kinHReal d 0+kinHReal d 1-1=2*(k:ℝ) by simp [kinHReal];linarith] at L
  exact L

#print axioms adaptive_high_pair_common
#print axioms adaptive_pair_nonresonant_zero
#print axioms adaptive_pair_even_resonance_jet
end AdS5CFT4.Perturbative.QSC.MixedQ
