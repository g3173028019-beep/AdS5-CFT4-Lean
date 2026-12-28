import AdS5CFT4.Perturbative.QSCAdaptivePairLimits

/-! Exact entire upper mixed-Q skew pairing at all Δ>4. Besides
the genuine anti-diagonal leading pairs there is only one possible
constant, the 01 bilinear, and it vanishes unless Δ is an even
integer. This identifies the actual resonant gauge freedom. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def resonantPhysicalPair(p0:Vec4)(d:ℝ)(e:ℂ):Mat4:=
  let L:=sympPair (kinLeading p0 d)
  !![0,e,0,L 0 3; -e,0,L 1 2,0;0,-L 1 2,0,0;-L 0 3,0,0,0]

theorem adaptive_pair_shape {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)(D:4<d)(Q:ChargeCap d q)
    (R:r=(fun w=>chiAction (p w)))(z:ℂ)(Z:High B.radius z):
    sympPair (S.adaptiveQ z)=resonantPhysicalPair (p 0) d (sympPair (S.adaptiveQ z) 0 1):=by
  let V:=S.adaptiveQ z
  have E02:sympPair V 0 2=0:=by
    apply adaptive_pair_nonresonant_zero S B D Q R z Z 0 2
    intro k H
    norm_num [kinHReal] at H
    linarith [show 0≤(k:ℝ) by positivity]
  have E03:sympPair V 0 3=sympPair (kinLeading (p 0) d) 0 3:=
    adaptive_pair_zero_leading S B D Q R z Z 0 3 (by norm_num [kinHReal] <;> linarith)
  have E12:sympPair V 1 2=sympPair (kinLeading (p 0) d) 1 2:=
    adaptive_pair_zero_leading S B D Q R z Z 1 2 (by norm_num [kinHReal] <;> linarith)
  have E13:sympPair V 1 3=0:=by
    apply adaptive_pair_nonresonant_zero S B D Q R z Z 1 3
    intro k H
    have K:(1:ℝ)=2*(k:ℝ):=by norm_num [kinHReal] at H;linarith
    have J:1=2*k:=by exact_mod_cast K
    omega
  have E23:sympPair V 2 3=0:=by
    apply adaptive_pair_nonresonant_zero S B D Q R z Z 2 3
    intro k H
    norm_num [kinHReal] at H
    linarith [show 0≤(k:ℝ) by positivity]
  change sympPair V=resonantPhysicalPair (p 0) d (sympPair V 0 1)
  ext i j
  fin_cases i <;>fin_cases j <;>simp [resonantPhysicalPair,sympPair_diag,E02,E03,E12,E13,E23,
    sympPair_antisym V 0 1,sympPair_antisym V 0 2,sympPair_antisym V 0 3,
    sympPair_antisym V 1 2,sympPair_antisym V 1 3,sympPair_antisym V 2 3]

theorem adaptive_pair_01_away {p r:ℂ→Vec4}{d:ℝ}{q:ℕ}
    (S:KinMatrixSeed p r d (adaptiveOrder q))(B:SeedBounds S)(D:4<d)(Q:ChargeCap d q)
    (R:r=(fun w=>chiAction (p w)))(z:ℂ)(Z:High B.radius z)
    (N:∀k:ℕ,d≠2*(k:ℝ)):sympPair (S.adaptiveQ z) 0 1=0:=by
  apply adaptive_pair_nonresonant_zero S B D Q R z Z 0 1
  intro k H
  apply N k
  norm_num [kinHReal] at H
  linarith

theorem adaptive_global_pair_shape {d:ℝ}{X:KonishiUpperData d}{q:ℕ}
    (V:AdaptiveMixed X q)(D:4<d)(Q:ChargeCap d q)
    (R:X.reducedR=(fun w=>chiAction (X.reducedP w)))(R0:X.R=(fun w=>chiAction (X.P w))):
    ∃e:ℂ,(∀z,0<z.im→sympPair (V.solution.Q z)=resonantPhysicalPair (X.reducedP 0) d e)∧
      ((∀k:ℕ,d≠2*(k:ℝ))→e=0):=by
  obtain ⟨n,N⟩:=above_exists V.upperHeight 0
  let z0:=rising 0 n
  let e:=sympPair (V.seed.adaptiveQ z0) 0 1
  refine ⟨e,?_,?_⟩
  · intro z _
    obtain ⟨m,M⟩:=above_exists V.upperHeight z
    rw [V.exactQ,extend_at_any_height _ _ _ _ V.forward _ m M]
    change sympPair (zChain X.P X.R z m*V.seed.adaptiveQ (rising z m))=_
    rw [R0]
    change (zChain X.P (fun w=>chiAction (X.P w)) z m*V.seed.adaptiveQ (rising z m))ᵀ*physicalChi*
      (zChain X.P (fun w=>chiAction (X.P w)) z m*V.seed.adaptiveQ (rising z m))=_
    rw [symplectic_conjugate _ _ (physical_chain_symplectic X.P z m)]
    change sympPair (V.seed.adaptiveQ (rising z m))=_
    rw [
      adaptive_pair_shape V.seed V.bounds D Q R _ (V.high _ M),
      adaptive_high_pair_common V.seed V.bounds D Q R _ _ (V.high _ M) (V.high _ N) 0 1]
  · intro K
    exact adaptive_pair_01_away V.seed V.bounds D Q R _ (V.high _ N) K

#print axioms adaptive_pair_shape
#print axioms adaptive_global_pair_shape
end AdS5CFT4.Perturbative.QSC.MixedQ
