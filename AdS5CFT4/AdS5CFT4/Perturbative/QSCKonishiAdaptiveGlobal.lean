import AdS5CFT4.Perturbative.QSCAdaptiveLeading
import AdS5CFT4.Perturbative.QSCAdaptiveHolomorphic
import AdS5CFT4.Perturbative.QSCKonishiGlobalMixed

/-! The actual integer-spin mixed-Q transport is
constructive at all real noninteger Δ>4 for genuine
charge-compatible analytic physical P data. Only
the finite seed order changes with the physical
powers. This is a genuine extension of the earlier
small dimension window, not a solution of nonlinear
gluing at arbitrary coupling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

structure AdaptiveMixed {d:ℝ}(X:KonishiUpperData d)(q:ℕ) where
  seed:KinMatrixSeed X.reducedP X.reducedR d (adaptiveOrder q)
  bounds:SeedBounds seed
  upperHeight:ℝ
  high:∀z,Above upperHeight z→High bounds.radius z
  forward:∀z,Above upperHeight z→seed.adaptiveQ z=zTransfer X.P X.R z*seed.adaptiveQ (z+I)
  solution:KonishiMixedSolution X
  exactQ:solution.Q=extendUpper X.P X.R seed.adaptiveQ upperHeight

theorem konishi_adaptive_exists(d:ℝ)(D:4<d)(J:NonintegerDim d)(q:ℕ)(K:ChargeCap d q)(X:KonishiUpperData d):
    Nonempty (AdaptiveMixed X q):=by
  have A:adaptiveOrder q=(3*q+3)+1:=by unfold adaptiveOrder;omega
  have E:Nonempty (KinMatrixSeed X.reducedP X.reducedR d (adaptiveOrder q)):=by
    rw [A]
    exact kin_matrix_seeds_all X.reducedP X.reducedR d D J X.evenP X.evenR X.leadingProducts (3*q+3)
  obtain ⟨S⟩:=E
  have L:det (S.matrix 0)≠0:=by rw [S.leading];exact kin_leading_det_all _ _ d D X.leadingProducts
  obtain ⟨B⟩:=seed_bounds_from_det S X.evenP X.evenR L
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
  have F:∀z,Above H z→S.adaptiveQ z=zTransfer X.P X.R z*S.adaptiveQ (z+I):=by
    intro z Z
    rw [zTransfer,X.asymP _ (asym _ (above_half _ Z)),X.asymR _ (asym _ (above_half _ Z))]
    exact adaptive_transport S B D K X.reducedNull z (high _ Z)
  let V:=extendUpper X.P X.R S.adaptiveQ H
  have holo:∀z,0<z.im→MatrixDiffAt V z:=by
    intro z Z
    exact extend_upper_holomorphic X.P X.R S.adaptiveQ H X.analyticP X.analyticR F
      (fun w W=>adaptive_holomorphic S B D K X.reducedNull w (high _ W)) z Z
  have detQ:∀z,0<z.im→det (V z)=det (kinLeading (X.reducedP 0) d):=
    extend_determinant X.P X.R S.adaptiveQ H _ X.nullUpper
      (fun w W=>adaptive_determinant S B D K X.reducedNull w (high _ W))
  have transfer(u:ℂ)(U0:1/2<u.im):lower V u=U (X.P u) (X.R u)*upper V u:=by
    have A:=extend_actual_transport X.P X.R S.adaptiveQ H F (u-I/2)
    change V (u-I/2)=zTransfer X.P X.R (u-I/2)*V (u-I/2+I) at A
    unfold zTransfer at A
    rw [show u-I/2+I/2=u by ring,show u-I/2+I=u+I/2 by ring] at A
    exact A
  have leading(z:ℂ)(Z:Above H z):Tendsto (fun n:ℕ=>powerNormalized kinM (kinH d) (V (rising z n)) (rising z n))
      atTop (𝓝 (kinLeading (X.reducedP 0) d)):=by
    apply (adaptive_leading S B D K X.reducedNull z (high _ Z)).congr
    intro n
    rw [show V (rising z n)=S.adaptiveQ (rising z n) from
      extend_agrees_high X.P X.R S.adaptiveQ H F _ (above_rising H z Z n)]
  exact ⟨⟨S,B,H,high,F,⟨V,holo,transfer,detQ,H,leading⟩,rfl⟩⟩

theorem konishi_mixed_noninteger(d:ℝ)(D:4<d)(J:NonintegerDim d)(X:KonishiUpperData d):
    Nonempty (KonishiMixedSolution X):=by
  obtain ⟨q,K⟩:=chargeCap_exists d
  obtain ⟨S⟩:=konishi_adaptive_exists d D J q K X
  exact ⟨S.solution⟩

theorem mixed_noninteger_det_nonzero {d:ℝ}{X:KonishiUpperData d}(S:KonishiMixedSolution X)
    (D:4<d)(z:ℂ)(Z:0<z.im):det (S.Q z)≠0:=by
  rw [S.determinant z Z]
  exact kin_leading_det_all _ _ d D X.leadingProducts

#print axioms konishi_mixed_noninteger
#print axioms mixed_noninteger_det_nonzero
end AdS5CFT4.Perturbative.QSC.MixedQ
