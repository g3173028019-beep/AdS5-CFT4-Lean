import AdS5CFT4.Perturbative.QSCGlobalUpperAnalytic

/-! Existence of a genuine holomorphic finite-integer-spin
Konishi mixed Q_{a|i} for physical charge-compatible
upper P data (4<Δ<5). This constructs Q from the P
functions, rather than assuming Q, a nonsingular sample,
or a norm-summable transfer defect. It does not solve
the remaining nonlinear P gluing equation selecting a
physical state and dimension. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

structure KonishiUpperData(d:ℝ) where
  reducedP:ℂ→Vec4
  reducedR:ℂ→Vec4
  evenP:EvenAnalytic reducedP
  evenR:EvenAnalytic reducedR
  reducedNull:∀w,reducedR w⬝ᵥreducedP w=0
  leadingProducts:∀a,reducedP 0 a*reducedR 0 a=kinProducts d a
  P:ℂ→Vec4
  R:ℂ→Vec4
  analyticP:UpperDiff P
  analyticR:UpperDiff R
  nullUpper:∀z,0<z.im→R z⬝ᵥP z=0
  asymHeight:ℝ
  asymP:∀z,Above asymHeight z→P z=physicalPChart reducedP z
  asymR:∀z,Above asymHeight z→R z=physicalRChart reducedR z

structure KonishiMixedSolution {d:ℝ}(X:KonishiUpperData d) where
  Q:ℂ→Mat4
  upperHolomorphic:∀z,0<z.im→MatrixDiffAt Q z
  physicalTransport:∀u,1/2<u.im→lower Q u=U (X.P u) (X.R u)*upper Q u
  determinant:∀z,0<z.im→det (Q z)=det (kinLeading (X.reducedP 0) d)
  asymHeight:ℝ
  commonLeading:∀z,Above asymHeight z→
    Tendsto (fun n:ℕ=>powerNormalized kinM (kinH d) (Q (rising z n)) (rising z n))
      atTop (𝓝 (kinLeading (X.reducedP 0) d))

theorem konishi_mixed_exists(d:ℝ)(D:4<d)(E:d<5)(X:KonishiUpperData d):
    Nonempty (KonishiMixedSolution X):=by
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
  let Q:=extendUpper X.P X.R S.highQ H
  have holo:∀z,0<z.im→MatrixDiffAt Q z:=by
    intro z Z
    exact extend_upper_holomorphic X.P X.R S.highQ H X.analyticP X.analyticR F
      (fun w W=>high_actual_holomorphic S B D E X.reducedNull w (high _ W)) z Z
  have detQ:∀z,0<z.im→det (Q z)=det (kinLeading (X.reducedP 0) d):=
    extend_determinant X.P X.R S.highQ H _ X.nullUpper
      (fun w W=>high_actual_determinant S B D E X.reducedNull w (high _ W))
  refine ⟨⟨Q,holo,?_,detQ,H,?_⟩⟩
  · intro u U0
    have A:=extend_actual_transport X.P X.R S.highQ H F (u-I/2)
    change Q (u-I/2)=zTransfer X.P X.R (u-I/2)*Q (u-I/2+I) at A
    unfold zTransfer at A
    rw [show u-I/2+I/2=u by ring,show u-I/2+I=u+I/2 by ring] at A
    exact A
  · intro z Z
    apply (high_actual_leading S B D E X.reducedNull z (high _ Z)).congr
    intro n
    rw [show Q (rising z n)=S.highQ (rising z n) from
      extend_agrees_high X.P X.R S.highQ H F _ (above_rising H z Z n)]

theorem KonishiMixedSolution.actual_nonsingular {d:ℝ}{X:KonishiUpperData d}(S:KonishiMixedSolution X)
    (D:4<d)(E:d<5)(z:ℂ)(Z:0<z.im):det (S.Q z)≠0:=by
  rw [S.determinant z Z]
  exact kin_leading_det _ _ d D E X.leadingProducts

theorem KonishiMixedSolution.actual_inverse_holomorphic {d:ℝ}{X:KonishiUpperData d}
    (S:KonishiMixedSolution X)(D:4<d)(E:d<5)(z:ℂ)(Z:0<z.im):
    MatrixDiffAt (fun u=>(S.Q u)⁻¹) z:=
  matrixDiff_inv _ _ (S.upperHolomorphic z Z) (S.actual_nonsingular D E z Z)

#print axioms konishi_mixed_exists
#print axioms KonishiMixedSolution.actual_inverse_holomorphic
end AdS5CFT4.Perturbative.QSC.MixedQ
