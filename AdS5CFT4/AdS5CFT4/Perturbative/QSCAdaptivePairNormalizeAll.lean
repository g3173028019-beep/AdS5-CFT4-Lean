import AdS5CFT4.Perturbative.QSCResonantShearTransport
import AdS5CFT4.Perturbative.QSCKonishiPairGlobal

/-! The true all-dimension adaptive mixed-Q admits the conventional
left-right symplectic normalization. The resonant shear is explicitly
zero away from even Δ; at even Δ it is genuine lower-weight freedom.
The original physical Q dual relation follows from the actual inverse. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

structure AdaptivePairNormalized {d:ℝ}{X:KonishiUpperData d}{q:ℕ}(V:AdaptiveMixed X q)(D:4<d) where
  shear:ℂ
  nonresonantZero:(∀j:ℕ,d≠2*(j:ℝ))→shear=0
  physical:NormalizedKonishiMixed X
  shearedOriginal:physical.original=shearMixed V.solution D shear

theorem adaptive_pair_normalize_all {d:ℝ}{X:KonishiUpperData d}{q:ℕ}
    (V:AdaptiveMixed X q)(D:4<d)(Q:ChargeCap d q)
    (R:X.reducedR=(fun w=>chiAction (X.reducedP w)))(R0:X.R=(fun w=>chiAction (X.P w))):
    Nonempty (AdaptivePairNormalized V D):=by
  obtain ⟨e,H,E⟩:=adaptive_global_pair_shape V D Q R R0
  let t:=e/(sympPair (kinLeading (X.reducedP 0) d) 1 2)
  let S:=shearMixed V.solution D t
  have J(z:ℂ)(Z:0<z.im):sympPair (S.Q z)=physicalPair (X.reducedP 0) d:=
    resonant_pair_gauge (X.reducedP 0) d e (V.solution.Q z)
      (mixed_noninteger_det_nonzero V.solution D z Z) (H z Z)
  let M:ℂ→Mat4:=fun z=>pairedQ (X.reducedP 0) d (S.Q z)
  have L(z:ℂ)(Z:0<z.im):sympPair (M z)= -physicalChi:=
    pairedQ_normalized _ _ _ (mixed_noninteger_det_nonzero S D z Z) (J z Z)
  have MR:∀z,0<z.im→MatrixDiffAt M z:=by
    intro z Z
    exact matrixDiff_mul S.Q (fun _=>diagonal (pairColumnScale (X.reducedP 0) d))
      z (S.upperHolomorphic z Z) (matrixDiff_const _ _)
  have TT:∀u,1/2<u.im→lower M u=U (X.P u) (X.R u)*upper M u:=by
    intro u Z
    unfold lower upper M pairedQ
    have A:=S.physicalTransport u Z
    unfold lower upper at A
    rw [A,Matrix.mul_assoc]
  let P:NormalizedKonishiMixed X:=
    ⟨S,J,M,rfl,L,MR,TT,fun z Z p=>normalized_Q_raising _ p (L z Z)⟩
  refine ⟨⟨t,?_,P,rfl⟩⟩
  intro A
  unfold t
  rw [E A,zero_div]

theorem normalized_konishi_noninteger_all(d:ℝ)(D:4<d)(N:NonintegerDim d)(X:KonishiUpperData d)
    (R:X.reducedR=(fun w=>chiAction (X.reducedP w)))(R0:X.R=(fun w=>chiAction (X.P w))):
    Nonempty (NormalizedKonishiMixed X):=by
  obtain ⟨q,Q⟩:=chargeCap_exists d
  obtain ⟨V⟩:=konishi_adaptive_exists d D N q Q X
  obtain ⟨W⟩:=adaptive_pair_normalize_all V D Q R R0
  exact ⟨W.physical⟩

#print axioms adaptive_pair_normalize_all
#print axioms normalized_konishi_noninteger_all
end AdS5CFT4.Perturbative.QSC.MixedQ
