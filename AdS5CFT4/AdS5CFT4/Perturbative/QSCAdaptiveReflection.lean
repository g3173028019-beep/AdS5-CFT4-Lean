import AdS5CFT4.Perturbative.QSCKonishiMixedReflection
import AdS5CFT4.Perturbative.QSCAdaptiveOrdered

/-! The actual adaptive ordered limit retains the
original physical source reflection whenever its
actual finite seed has the proper signed reality.
No nonresonance is needed for this implication. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped ComplexConjugate Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false
theorem generic_reflected_finite_iterate {d:ℝ}{k:ℕ}(X:KonishiUpperData d)(S:KinMatrixSeed X.reducedP X.reducedR d k)
    (s:Vec4)(Sign:RowSigns s)(PR:UpperReflect s X.P)(RR:UpperReflect s X.R)
    (RealB:∀i,Reality (-s) (S.colSeeds i).B)(z:ℂ)(Z:0<z.im)(n:ℕ):
    zChain X.P X.R (upperFlip z) n*S.full (rising (upperFlip z) n)=
      matrixReflection s d (zChain X.P X.R z n*S.full (rising z n)):=by
  have W:0<(rising z n).im:=by rw [rising_im];positivity
  rw [zChain_reflect s Sign X.P X.R PR RR z Z n,←upperFlip_rising,seed_full_reflect S s Sign RealB _ W]
  unfold matrixReflection
  rw [conjMat_mul]
  let D:=diagonal (rowFlip s)
  have DD:D*D=1:=diag_rowFlip_square s Sign
  change D*conjMat (zChain X.P X.R z n)*D*
      (D*conjMat (S.full (rising z n))*diagonal (colFlip d))=_
  calc
    _=D*conjMat (zChain X.P X.R z n)*(D*D)*conjMat (S.full (rising z n))*diagonal (colFlip d):=by noncomm_ring
    _=_:=by rw [DD,mul_one];noncomm_ring

theorem adaptive_high_mixed_reflect {d:ℝ}{q:ℕ}(X:KonishiUpperData d)(S:KinMatrixSeed X.reducedP X.reducedR d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(E:ChargeCap d q)(s:Vec4)(Sign:RowSigns s)(PR:UpperReflect s X.P)(RR:UpperReflect s X.R)
    (RealB:∀i,Reality (-s) (S.colSeeds i).B)(z:ℂ)(Z:High B.radius z)(A:Above X.asymHeight z):
    S.adaptiveQ (upperFlip z)=matrixReflection s d (S.adaptiveQ z):=by
  have W:High B.radius (upperFlip z):=by simpa [High] using Z
  have A0:Above X.asymHeight (upperFlip z):=by simpa [Above] using A
  have H:=adaptive_finite_limit S B D E X.reducedNull z Z
  have V:=adaptive_finite_limit S B D E X.reducedNull (upperFlip z) W
  have U:∀u,Above X.asymHeight u→(fun n:ℕ=>zChain (physicalPChart X.reducedP) (physicalRChart X.reducedR) u n*S.full (rising u n))=
      (fun n:ℕ=>zChain X.P X.R u n*S.full (rising u n)):=by
    intro u Y
    funext n
    rw [chart_chain_actual X u Y n]
  rw [U z A] at H
  rw [U (upperFlip z) A0] at V
  have J:0<z.im:=by have T:=Z.1;linarith
  have K: Tendsto (fun n:ℕ=>zChain X.P X.R (upperFlip z) n*S.full (rising (upperFlip z) n))
      atTop (𝓝 (matrixReflection s d (S.adaptiveQ z))):=by
    apply ((matrixReflection_cont s d).continuousAt.tendsto.comp H).congr
    intro n
    exact (generic_reflected_finite_iterate X S s Sign PR RR RealB z J n).symm
  exact tendsto_nhds_unique V K

theorem adaptive_full_mixed_reflect {d:ℝ}{q:ℕ}(X:KonishiUpperData d)(S:KinMatrixSeed X.reducedP X.reducedR d (adaptiveOrder q))(B:SeedBounds S)
    (D:4<d)(E:ChargeCap d q)(s:Vec4)(Sign:RowSigns s)(PR:UpperReflect s X.P)(RR:UpperReflect s X.R)
    (RealB:∀i,Reality (-s) (S.colSeeds i).B)(H:ℝ)
    (high:∀z,Above H z→High B.radius z)(asym:∀z,Above H z→Above X.asymHeight z)
    (F:∀z,Above H z→S.adaptiveQ z=zTransfer X.P X.R z*S.adaptiveQ (z+I))
    (z:ℂ)(Z:0<z.im):
    extendUpper X.P X.R S.adaptiveQ H (upperFlip z)=matrixReflection s d (extendUpper X.P X.R S.adaptiveQ H z):=by
  obtain ⟨n,A⟩:=above_exists H z
  have W:Above H (rising (upperFlip z) n):=by rw [←upperFlip_rising];simpa [Above] using A
  rw [extend_at_any_height _ _ _ H F z n A,extend_at_any_height _ _ _ H F _ n W,
    zChain_reflect s Sign X.P X.R PR RR z Z n,←upperFlip_rising,
    adaptive_high_mixed_reflect X S B D E s Sign PR RR RealB _ (high _ A) (asym _ A)]
  unfold matrixReflection
  rw [conjMat_mul]
  let G:=diagonal (rowFlip s)
  have GG:G*G=1:=diag_rowFlip_square s Sign
  change G*conjMat (zChain X.P X.R z n)*G*
      (G*conjMat (S.adaptiveQ (rising z n))*diagonal (colFlip d))=_
  calc
    _=G*conjMat (zChain X.P X.R z n)*(G*G)*conjMat (S.adaptiveQ (rising z n))*diagonal (colFlip d):=by noncomm_ring
    _=_:=by rw [GG,mul_one];noncomm_ring

#print axioms adaptive_full_mixed_reflect
end AdS5CFT4.Perturbative.QSC.MixedQ
