import AdS5CFT4.Perturbative.QSCKonishiPairNormalize
import AdS5CFT4.Perturbative.QSCKonishiGlobalMixed

/-! Actual normalized mixed-Q and raised/lowered
physical Q on the entire upper half-plane, for arbitrary
charge-compatible left-right Laurent P data. The
symplectic normalization is derived from physical
asymptotics and transfer, not independently imposed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem extended_pair_exact {p r:ℂ→Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(R:r=(fun w=>chiAction (p w)))(P:ℂ→Vec4)(H:ℝ)
    (A:∀z,Above H z→High B.radius z)
    (F:∀z,Above H z→S.highQ z=zTransfer P (fun w=>chiAction (P w)) z*S.highQ (z+I))(z:ℂ):
    sympPair (extendUpper P (fun w=>chiAction (P w)) S.highQ H z)=physicalPair (p 0) d:=by
  obtain ⟨n,Z⟩:=above_exists H z
  rw [extend_at_any_height _ _ _ H F z n Z]
  change (zChain P (fun w=>chiAction (P w)) z n*S.highQ (rising z n))ᵀ*physicalChi*
     (zChain P (fun w=>chiAction (P w)) z n*S.highQ (rising z n))=_
  rw [symplectic_conjugate _ _ (physical_chain_symplectic P z n)]
  exact high_pair_exact S B D E R _ (A _ Z)

theorem paired_upper_transport(p0:Vec4)(d:ℝ)(P R:ℂ→Vec4)(q:ℂ→Mat4)(z:ℂ)
    (H:q z=zTransfer P R z*q (z+I)):
    pairedQ p0 d (q z)=zTransfer P R z*pairedQ p0 d (q (z+I)):=by
  unfold pairedQ
  rw [H,Matrix.mul_assoc]

structure NormalizedKonishiMixed {d:ℝ}(X:KonishiUpperData d) where
  original:KonishiMixedSolution X
  originalPair:∀z,0<z.im→sympPair (original.Q z)=physicalPair (X.reducedP 0) d
  Q:ℂ→Mat4
  actual:Q=(fun z=>pairedQ (X.reducedP 0) d (original.Q z))
  normalizedPair:∀z,0<z.im→sympPair (Q z)= -physicalChi
  upperHolomorphic:∀z,0<z.im→MatrixDiffAt Q z
  physicalTransport:∀u,1/2<u.im→lower Q u=U (X.P u) (X.R u)*upper Q u
  raising:∀z,0<z.im→∀P:Vec4,upQ P (Q z)=chiAction (downQ (chiAction P) (Q z))

theorem normalized_konishi_mixed_exists(d:ℝ)(D:4<d)(E:d<5)(X:KonishiUpperData d)
    (R:X.reducedR=(fun w=>chiAction (X.reducedP w)))(R0:X.R=(fun w=>chiAction (X.P w))):
    Nonempty (NormalizedKonishiMixed X):=by
  obtain ⟨S⟩:=kin_matrix_seeds X.reducedP X.reducedR d D E X.evenP X.evenR X.leadingProducts 15
  obtain ⟨B⟩:=seed_bounds_exist S X.evenP X.evenR D E X.leadingProducts
  let H:=max X.asymHeight (max 1 B.radius⁻¹)
  have high(z:ℂ)(Z:Above H z):High B.radius z:=by
    have A:1≤H:=(le_max_left _ _).trans (le_max_right _ _)
    have C:B.radius⁻¹≤H:=(le_max_right _ _).trans (le_max_right _ _)
    exact ⟨A.trans_lt Z,C.trans_lt Z⟩
  have asym(z:ℂ)(Z:Above H z):Above X.asymHeight z:=(le_max_left _ _).trans_lt Z
  have above_half(z:ℂ)(Z:Above H z):Above H (z+I/2):=by
    unfold Above at *
    simp [Complex.add_im,Complex.div_im]
    linarith
  have F:∀z,Above H z→S.highQ z=zTransfer X.P X.R z*S.highQ (z+I):=by
    intro z Z
    rw [zTransfer,X.asymP _ (asym _ (above_half _ Z)),X.asymR _ (asym _ (above_half _ Z))]
    exact high_actual_transport S B D E X.reducedNull z (high _ Z)
  let Q0:=extendUpper X.P X.R S.highQ H
  have holo:∀z,0<z.im→MatrixDiffAt Q0 z:=by
    intro z Z
    exact extend_upper_holomorphic X.P X.R S.highQ H X.analyticP X.analyticR F
      (fun w W=>high_actual_holomorphic S B D E X.reducedNull w (high _ W)) z Z
  have detQ:∀z,0<z.im→det (Q0 z)=det (kinLeading (X.reducedP 0) d):=
    extend_determinant X.P X.R S.highQ H _ X.nullUpper
      (fun w W=>high_actual_determinant S B D E X.reducedNull w (high _ W))
  have TT:∀u,1/2<u.im→lower Q0 u=U (X.P u) (X.R u)*upper Q0 u:=by
    intro u U0
    have A:=extend_actual_transport X.P X.R S.highQ H F (u-I/2)
    change Q0 (u-I/2)=zTransfer X.P X.R (u-I/2)*Q0 (u-I/2+I) at A
    unfold zTransfer at A
    rw [show u-I/2+I/2=u by ring,show u-I/2+I=u+I/2 by ring] at A
    exact A
  have lead:∀z,Above H z→Tendsto (fun n:ℕ=>powerNormalized kinM (kinH d) (Q0 (rising z n)) (rising z n))
      atTop (𝓝 (kinLeading (X.reducedP 0) d)):=by
    intro z Z
    apply (high_actual_leading S B D E X.reducedNull z (high _ Z)).congr
    intro n
    rw [show Q0 (rising z n)=S.highQ (rising z n) from
      extend_agrees_high X.P X.R S.highQ H F _ (above_rising H z Z n)]
  let U0:KonishiMixedSolution X:=⟨Q0,holo,TT,detQ,H,lead⟩
  have PA(z:ℂ):sympPair (Q0 z)=physicalPair (X.reducedP 0) d:=by
    unfold Q0
    rw [R0]
    exact extended_pair_exact S B D E R X.P H high (by simpa only [R0] using F) z
  let Q:ℂ→Mat4:=fun z=>pairedQ (X.reducedP 0) d (Q0 z)
  have PN:∀z,0<z.im→sympPair (Q z)= -physicalChi:=by
    intro z Z
    apply pairedQ_normalized _ _ _
    · exact U0.actual_nonsingular D E z Z
    · exact PA z
  refine ⟨⟨U0,fun z _=>PA z,Q,rfl,PN,?_,?_,fun z Z p=>normalized_Q_raising _ p (PN z Z)⟩⟩
  · intro z Z
    exact matrixDiff_mul Q0 (fun _=>diagonal (pairColumnScale (X.reducedP 0) d)) z
      (holo z Z) (matrixDiff_const _ _)
  · intro u Z
    unfold lower upper Q pairedQ
    have A:=TT u Z
    unfold lower upper at A
    rw [A,Matrix.mul_assoc]

#print axioms extended_pair_exact
#print axioms normalized_konishi_mixed_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
