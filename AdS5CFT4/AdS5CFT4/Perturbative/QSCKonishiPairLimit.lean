import AdS5CFT4.Perturbative.QSCKonishiPairPower

/-! Physical Konishi charge powers and even asymptotic
seed enforce the actual anti-diagonal pairing at the
upper mixed matrix. In particular the positive powers
d in (4,5) and 1 cannot hide a constant pairing in an
even analytic inverse-rapidity jet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem high_pair_entry_limit {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(R:r=(fun w=>chiAction (p w)))
    (z:ℂ)(Z:High B.radius z)(i j:Fin 4):
    Tendsto (amplified (rising z) (kinHReal d i+kinHReal d j-1) (fun w=>sympPair (S.matrix w) i j)) atTop
      (𝓝 (sympPair (S.highQ z) i j)):=by
  have H:=finite_seed_pair_limit S B D E R z Z
  have A:Continuous (fun Q:Mat4=>Q i j):=(continuous_apply j).comp (continuous_apply i)
  have T:=A.continuousAt.tendsto.comp H
  apply T.congr
  intro n
  exact seed_pair_power_entry S _ (high_nonzero _ _ (high_rising _ _ Z n)) i j

theorem high_pair_negative_zero {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(R:r=(fun w=>chiAction (p w)))
    (z:ℂ)(Z:High B.radius z)(i j:Fin 4)(N:kinHReal d i+kinHReal d j-1<0):
    sympPair (S.highQ z) i j=0:=by
  exact tendsto_nhds_unique (high_pair_entry_limit S B D E R z Z i j)
    (negative_amplified_zero (rising z) (vertical_inverse_tendsto z B.radius Z) _ N _ (seed_pair_analytic S i j).continuousAt)

theorem high_pair_positive_zero {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(R:r=(fun w=>chiAction (p w)))
    (z:ℂ)(Z:High B.radius z)(i j:Fin 4)(k:ℕ)
    (N:2*(k:ℝ)<kinHReal d i+kinHReal d j-1)(M:kinHReal d i+kinHReal d j-1<2*(k:ℝ)+2):
    sympPair (S.highQ z) i j=0:=
  even_amplified_limit_zero (rising z) (vertical_inverse_tendsto z B.radius Z)
    (fun n=>high_nonzero _ _ (high_rising _ _ Z n)) k _ N M _ (seed_pair_analytic S i j)
    (seed_pair_even S i j) _ (high_pair_entry_limit S B D E R z Z i j)

theorem high_pair_zero_leading {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(R:r=(fun w=>chiAction (p w)))
    (z:ℂ)(Z:High B.radius z)(i j:Fin 4)(N:kinHReal d i+kinHReal d j-1=0):
    sympPair (S.highQ z) i j=sympPair (kinLeading (p 0) d) i j:=by
  have H:=high_pair_entry_limit S B D E R z Z i j
  rw [N] at H
  have A:Tendsto (fun n:ℕ=>sympPair (S.matrix (rising z n)⁻¹) i j) atTop
      (𝓝 (sympPair (S.matrix 0) i j)):=(seed_pair_analytic S i j).continuousAt.tendsto.comp
        (vertical_inverse_tendsto z B.radius Z)
  have T:Tendsto (amplified (rising z) 0 (fun w=>sympPair (S.matrix w) i j)) atTop
      (𝓝 (sympPair (S.matrix 0) i j)):=by
    apply A.congr
    intro n
    unfold amplified
    simp
  exact (tendsto_nhds_unique H T).trans (by rw [S.leading])

def physicalPair(p0:Vec4)(d:ℝ):Mat4:=
  let L:=sympPair (kinLeading p0 d)
  !![0,0,0,L 0 3;0,0,L 1 2,0;0,-L 1 2,0,0;-L 0 3,0,0,0]

theorem high_pair_exact {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(R:r=(fun w=>chiAction (p w)))
    (z:ℂ)(Z:High B.radius z):
    sympPair (S.highQ z)=physicalPair (p 0) d:=by
  let Q:=S.highQ z
  have E01:sympPair Q 0 1=0:=high_pair_positive_zero S B D E R z Z 0 1 2
    (by norm_num [kinHReal];linarith) (by norm_num [kinHReal];linarith)
  have E02:sympPair Q 0 2=0:=high_pair_negative_zero S B D E R z Z 0 2 (by norm_num [kinHReal] <;> linarith)
  have E03:sympPair Q 0 3=sympPair (kinLeading (p 0) d) 0 3:=
    high_pair_zero_leading S B D E R z Z 0 3 (by norm_num [kinHReal] <;> linarith)
  have E12:sympPair Q 1 2=sympPair (kinLeading (p 0) d) 1 2:=
    high_pair_zero_leading S B D E R z Z 1 2 (by norm_num [kinHReal] <;> linarith)
  have E13:sympPair Q 1 3=0:=high_pair_positive_zero S B D E R z Z 1 3 0
    (by norm_num [kinHReal] <;> linarith) (by norm_num [kinHReal] <;> linarith)
  have E23:sympPair Q 2 3=0:=high_pair_negative_zero S B D E R z Z 2 3 (by norm_num [kinHReal];linarith)
  change sympPair Q=physicalPair (p 0) d
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [physicalPair,sympPair_diag,E01,E02,E03,E12,E13,E23,
      sympPair_antisym Q 0 1,sympPair_antisym Q 0 2,sympPair_antisym Q 0 3,
      sympPair_antisym Q 1 2,sympPair_antisym Q 1 3,sympPair_antisym Q 2 3]

#print axioms high_pair_entry_limit
#print axioms high_pair_exact
end AdS5CFT4.Perturbative.QSC.MixedQ
