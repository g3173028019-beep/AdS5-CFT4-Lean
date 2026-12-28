import AdS5CFT4.Perturbative.QSCKonishiTransferReflection

/-! True reflection of the constructed mixed Q, by the
actual finite transfer limit. No independent asymptotic
parity property of the physical solution is assumed.
The underlying seed is the previously constructed real
coefficient seed, its choice immaterial by canonical
mixed-Q uniqueness. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped ComplexConjugate Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem chart_chain_actual {d:ℝ}(X:KonishiUpperData d)(z:ℂ)(Z:Above X.asymHeight z)(n:ℕ):
    zChain X.P X.R z n=zChain (physicalPChart X.reducedP) (physicalRChart X.reducedR) z n:=by
  induction n with
  | zero =>rfl
  | succ n ih =>
    have J:Above X.asymHeight (rising z n+I/2):=by
      have A:=above_rising _ _ Z n
      unfold Above at A ⊢
      simp [Complex.add_im,Complex.div_im]
      linarith
    rw [zChain,zChain,ih,zTransfer,zTransfer,X.asymP _ J,X.asymR _ J]

def matrixReflection(s:Vec4)(d:ℝ)(Q:Mat4):Mat4:=
  diagonal (rowFlip s)*conjMat Q*diagonal (colFlip d)

theorem matrixReflection_cont(s:Vec4)(d:ℝ):Continuous (matrixReflection s d):=
  (continuous_const.mul conjMat_cont).mul continuous_const

theorem reflected_finite_iterate {d:ℝ}(X:KonishiUpperData d)(S:KinMatrixSeed X.reducedP X.reducedR d 16)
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

theorem high_mixed_reflect {d:ℝ}(X:KonishiUpperData d)(S:KinMatrixSeed X.reducedP X.reducedR d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(s:Vec4)(Sign:RowSigns s)(PR:UpperReflect s X.P)(RR:UpperReflect s X.R)
    (RealB:∀i,Reality (-s) (S.colSeeds i).B)(z:ℂ)(Z:High B.radius z)(A:Above X.asymHeight z):
    S.highQ (upperFlip z)=matrixReflection s d (S.highQ z):=by
  have W:High B.radius (upperFlip z):=by simpa [High] using Z
  have A0:Above X.asymHeight (upperFlip z):=by simpa [Above] using A
  have H:=high_finite_iterate_limit S B D E X.reducedNull z Z
  have V:=high_finite_iterate_limit S B D E X.reducedNull (upperFlip z) W
  have U:∀u,Above X.asymHeight u→(fun n:ℕ=>zChain (physicalPChart X.reducedP) (physicalRChart X.reducedR) u n*S.full (rising u n))=
      (fun n:ℕ=>zChain X.P X.R u n*S.full (rising u n)):=by
    intro u Y
    funext n
    rw [chart_chain_actual X u Y n]
  rw [U z A] at H
  rw [U (upperFlip z) A0] at V
  have J:0<z.im:=by have T:=Z.1;linarith
  have K: Tendsto (fun n:ℕ=>zChain X.P X.R (upperFlip z) n*S.full (rising (upperFlip z) n))
      atTop (𝓝 (matrixReflection s d (S.highQ z))):=by
    apply ((matrixReflection_cont s d).continuousAt.tendsto.comp H).congr
    intro n
    exact (reflected_finite_iterate X S s Sign PR RR RealB z J n).symm
  exact tendsto_nhds_unique V K

theorem full_mixed_reflect {d:ℝ}(X:KonishiUpperData d)(S:KinMatrixSeed X.reducedP X.reducedR d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(s:Vec4)(Sign:RowSigns s)(PR:UpperReflect s X.P)(RR:UpperReflect s X.R)
    (RealB:∀i,Reality (-s) (S.colSeeds i).B)(H:ℝ)
    (high:∀z,Above H z→High B.radius z)(asym:∀z,Above H z→Above X.asymHeight z)
    (F:∀z,Above H z→S.highQ z=zTransfer X.P X.R z*S.highQ (z+I))
    (z:ℂ)(Z:0<z.im):
    extendUpper X.P X.R S.highQ H (upperFlip z)=matrixReflection s d (extendUpper X.P X.R S.highQ H z):=by
  obtain ⟨n,A⟩:=above_exists H z
  have W:Above H (rising (upperFlip z) n):=by rw [←upperFlip_rising];simpa [Above] using A
  rw [extend_at_any_height _ _ _ H F z n A,extend_at_any_height _ _ _ H F _ n W,
    zChain_reflect s Sign X.P X.R PR RR z Z n,←upperFlip_rising,
    high_mixed_reflect X S B D E s Sign PR RR RealB _ (high _ A) (asym _ A)]
  unfold matrixReflection
  rw [conjMat_mul]
  let G:=diagonal (rowFlip s)
  have GG:G*G=1:=diag_rowFlip_square s Sign
  change G*conjMat (zChain X.P X.R z n)*G*
      (G*conjMat (S.highQ (rising z n))*diagonal (colFlip d))=_
  calc
    _=G*conjMat (zChain X.P X.R z n)*(G*G)*conjMat (S.highQ (rising z n))*diagonal (colFlip d):=by noncomm_ring
    _=_:=by rw [GG,mul_one];noncomm_ring

#print axioms high_mixed_reflect
#print axioms full_mixed_reflect
end AdS5CFT4.Perturbative.QSC.MixedQ
