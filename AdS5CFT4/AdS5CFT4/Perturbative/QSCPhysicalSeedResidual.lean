import AdS5CFT4.Perturbative.QSCPhysicalSeedPowers

/-! The analytic inverse-rapidity residual is the exact
physical unnormalized finite-difference defect. The
nilpotent physical rank-one interaction converts the
symmetric equation into the original downward update. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

def rawSym(T F G:Mat4):Mat4:=F-G-(1/2:ℂ) • (T*(F+G))
def normalizedSym(w:ℂ)(K F G:Mat4):Mat4:=F-G-(w/2) • (K*(F+G))

theorem raw_defect_equiv(T F G:Mat4)(N:T*T=0):
    F-(1+T)*G=rawSym T F G+(1/2:ℂ) • (T*rawSym T F G):=by
  unfold rawSym
  rw [add_mul,one_mul,mul_sub,mul_sub,Matrix.mul_smul,←mul_assoc,N,zero_mul,smul_zero,sub_zero,mul_add]
  module

theorem factor_rank_product(L H T K R:Mat4)(w:ℂ)(E:T*L=L*(w • K)):
    T*(L*R*H)=L*(w • (K*R))*H:=by
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,E,Matrix.mul_assoc L,Matrix.smul_mul]

theorem rawSym_factored(L H T K F G:Mat4)(w:ℂ)(E:T*L=L*(w • K)):
    rawSym T (L*F*H) (L*G*H)=L*normalizedSym w K F G*H:=by
  unfold rawSym normalizedSym
  rw [←sub_mul,←mul_sub,←add_mul,←mul_add,
    factor_rank_product L H T K _ w E,←Matrix.smul_mul,←Matrix.mul_smul,smul_smul]
  rw [show (1/2:ℂ)*w=w/2 by ring]
  simp only [mul_sub,sub_mul]

theorem normalizedSym_seed {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(w:ℂ):
    normalizedSym w (vecMulVec (p w) (r w)) (S.shifted (-I/2) w) (S.shifted (I/2) w)=
      w^(2*k+1) • S.residual w:=by
  ext a i
  have E:normalizedSym w (vecMulVec (p w) (r w)) (S.shifted (-I/2) w) (S.shifted (I/2) w) a i=
      actualResidual p r kinM (kinH d i) (S.colSeeds i).B w a:=by
    unfold normalizedSym actualResidual symResidual KinMatrixSeed.shifted
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,vecMulVec_apply,Matrix.add_apply]
    simp only [Fin.sum_univ_four]
    ring
  rw [E,(S.colSeeds i).factor,Matrix.smul_apply,smul_eq_mul]
  rfl

def KinMatrixSeed.correctedResidual {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(w:ℂ):Mat4:=
  S.residual w+(w/2) • (vecMulVec (p w) (r w)*S.residual w)

theorem KinMatrixSeed.physical_defect_factor {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (u:ℂ)(Z:1/2<u.im)(N:r u⁻¹⬝ᵥp u⁻¹=0):
    S.full (u-I/2)-U (physicalPChart p u) (physicalRChart r u)*S.full (u+I/2)=
      powerDiag u (fun a=> -kinM a)*(u⁻¹^(2*k+1) • S.correctedResidual u⁻¹)*powerDiag u (kinH d):=by
  have Z0:0<u.im:=by linarith
  have Zm:0<(u+ -I/2).im:=by simp [Complex.add_im,Complex.div_im]; linarith
  have Zp:0<(u+I/2).im:=by simp [Complex.add_im,Complex.div_im]; linarith
  rw [show u-I/2=u+ -I/2 by ring,S.shift_exact u (-I/2) Z0 Zm,S.shift_exact u (I/2) Z0 Zp]
  let L:=powerDiag u (fun a=> -kinM a)
  let H:=powerDiag u (kinH d)
  let T:=vecMulVec (physicalPChart p u) (physicalRChart r u)
  let K:=vecMulVec (p u⁻¹) (r u⁻¹)
  let F:=S.shifted (-I/2) u⁻¹
  let G:=S.shifted (I/2) u⁻¹
  have E:T*L=L*(u⁻¹ • K):=physical_rank_factor _ _ _ (upper_nonzero _ Z0)
  have T0:T*T=0:=rank_nilpotent _ _ (physical_null_factor _ _ _ (upper_nonzero _ Z0) N)
  change L*F*H-(1+T)*(L*G*H)=L*(u⁻¹^(2*k+1) • S.correctedResidual u⁻¹)*H
  rw [raw_defect_equiv T _ _ T0,rawSym_factored L H T K F G _ E]
  have W:normalizedSym u⁻¹ K F G=u⁻¹^(2*k+1) • S.residual u⁻¹:=normalizedSym_seed S _
  rw [W,factor_rank_product L H T K _ _ E]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  unfold KinMatrixSeed.correctedResidual
  rw [mul_add,add_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul]
  rw [show (1/2:ℂ)*(u⁻¹*(u⁻¹^(2*k+1)))=u⁻¹^(2*k+1)*(u⁻¹/2) by ring]

#print axioms raw_defect_equiv
#print axioms normalizedSym_seed
#print axioms KinMatrixSeed.physical_defect_factor
end AdS5CFT4.Perturbative.QSC.MixedQ
