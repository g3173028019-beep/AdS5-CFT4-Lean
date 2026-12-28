import AdS5CFT4.Perturbative.QSCKonishiPhysicalSeeds
import AdS5CFT4.Perturbative.QSCUpperShiftPowers

/-! Literal physical P, P^a and finite asymptotic Q matrix
on a nonzero upper rapidity, not a formal power series.
The true source normalization factors lower/upper shifts
as diagonal powers times the exact reduced chart fields. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

def powerDiag(z:ℂ)(s:Vec4):Mat4:=diagonal (fun a=>z^(s a))
def physicalPChart(p:ℂ→Vec4)(z:ℂ):Vec4:=fun a=>z^(-kinM a)*p z⁻¹ a
def physicalRChart(r:ℂ→Vec4)(z:ℂ):Vec4:=fun a=>z^(kinM a-1)*r z⁻¹ a

def KinMatrixSeed.full {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ):Mat4:=
  powerDiag z (fun a=> -kinM a)*S.matrix z⁻¹*powerDiag z (kinH d)

def KinMatrixSeed.shifted {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(c w:ℂ):Mat4:=
  fun a i=>shiftedField (fun b=>kinH d i-kinM b) (S.colSeeds i).B c w a

theorem KinMatrixSeed.full_entry {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ)
    (Z:z≠0)(a i:Fin 4):S.full z a i=z^(kinH d i-kinM a)*S.matrix z⁻¹ a i:=by
  unfold KinMatrixSeed.full powerDiag
  rw [mul_diagonal,diagonal_mul]
  calc
    _=(z^(-kinM a)*z^(kinH d i))*S.matrix z⁻¹ a i:=by ring
    _=_:=by rw [←cpow_add _ _ Z,show -kinM a+kinH d i=kinH d i-kinM a by ring]

theorem KinMatrixSeed.shift_exact {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (z c:ℂ)(Z:0<z.im)(C:0<(z+c).im):
    S.full (z+c)=powerDiag z (fun a=> -kinM a)*S.shifted c z⁻¹*powerDiag z (kinH d):=by
  ext a i
  rw [S.full_entry _ (upper_nonzero _ C)]
  unfold powerDiag
  rw [mul_diagonal,diagonal_mul]
  rw [upper_shift_power z c _ Z C,inverse_shift_coord z c (upper_nonzero _ Z)]
  unfold KinMatrixSeed.shifted shiftedField KinMatrixSeed.matrix
  rw [show z^(kinH d i-kinM a)=z^(-kinM a)*z^(kinH d i) by rw [←cpow_add _ _ (upper_nonzero _ Z)];congr 1;ring]
  ring

theorem powerDiag_inverse(z:ℂ)(s:Vec4)(Z:z≠0):
    powerDiag z s*powerDiag z (fun a=> -s a)=1 ∧ powerDiag z (fun a=> -s a)*powerDiag z s=1:=by
  unfold powerDiag
  constructor
  · rw [diagonal_mul_diagonal]
    congr 1
    funext a
    rw [←cpow_add _ _ Z,add_neg_cancel,cpow_zero]
  · rw [diagonal_mul_diagonal]
    congr 1
    funext a
    rw [←cpow_add _ _ Z,neg_add_cancel,cpow_zero]

theorem physical_rank_factor(p r:ℂ→Vec4)(z:ℂ)(Z:z≠0):
    vecMulVec (physicalPChart p z) (physicalRChart r z)*powerDiag z (fun a=> -kinM a)=
      powerDiag z (fun a=> -kinM a)*(z⁻¹ • vecMulVec (p z⁻¹) (r z⁻¹)):=by
  ext a b
  unfold physicalPChart physicalRChart powerDiag
  rw [mul_diagonal,diagonal_mul,vecMulVec_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
  have E:z^(kinM b-1)*z^(-kinM b)=z⁻¹:=by
    rw [←cpow_add _ _ Z,show kinM b-1+ -kinM b= -1 by ring,cpow_neg,cpow_one]
  linear_combination z^(-kinM a)*p z⁻¹ a*r z⁻¹ b*E

theorem physical_null_factor(p r:ℂ→Vec4)(z:ℂ)(Z:z≠0)(R:r z⁻¹⬝ᵥp z⁻¹=0):
    physicalRChart r z⬝ᵥphysicalPChart p z=0:=by
  unfold dotProduct physicalPChart physicalRChart
  calc
    _=∑a:Fin 4,z⁻¹*(r z⁻¹ a*p z⁻¹ a):=by
      apply Finset.sum_congr rfl
      intro a _
      have E:z^(kinM a-1)*z^(-kinM a)=z⁻¹:=by
        rw [←cpow_add _ _ Z,show kinM a-1+ -kinM a= -1 by ring,cpow_neg,cpow_one]
      linear_combination r z⁻¹ a*p z⁻¹ a*E
    _=_:=by rw [←Finset.mul_sum];change z⁻¹*(r z⁻¹⬝ᵥp z⁻¹)=_;rw [R,mul_zero]

#print axioms KinMatrixSeed.shift_exact
#print axioms physical_rank_factor
#print axioms physical_null_factor
end AdS5CFT4.Perturbative.QSC.MixedQ
