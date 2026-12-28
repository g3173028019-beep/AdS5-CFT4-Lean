import AdS5CFT4.Perturbative.QSCKonishiSeedPair
import AdS5CFT4.Perturbative.QSCEvenAsymptoticLimit

/-! The genuine seed pairing has the exact physical
power factor z^(h_i+h_j−1) times an even analytic
inverse-rapidity function. The exponent −1 is fixed by
the nonzero entries of the original antisymmetric χ
and the actual S⁵ charges. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

theorem chi_charge_support(i j:Fin 4)(N:physicalChi i j≠0):kinM i+kinM j=1:=by
  fin_cases i <;>fin_cases j <;>norm_num [physicalChi,AdS5CFT4.Perturbative.QSC.chi,kinM] at *

theorem chi_power_support(z:ℂ)(Z:z≠0):
    sympPair (powerDiag z (fun a=> -kinM a))=z⁻¹ • physicalChi:=by
  ext a b
  unfold sympPair powerDiag
  rw [diagonal_transpose,mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  by_cases C:physicalChi a b=0
  · simp [C]
  · have H:=chi_charge_support a b C
    rw [show z^(-kinM a)*physicalChi a b*z^(-kinM b)=(z^(-kinM a)*z^(-kinM b))*physicalChi a b by ring,
      ←cpow_add _ _ Z,show -kinM a+ -kinM b= -1 by linear_combination -H,cpow_neg,cpow_one]

theorem powerDiag_transpose(z:ℂ)(s:Vec4):(powerDiag z s)ᵀ=powerDiag z s:=by
  unfold powerDiag
  rw [diagonal_transpose]

theorem seed_pair_power_matrix {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ)(Z:z≠0):
    sympPair (S.full z)=
      powerDiag z (kinH d)*(z⁻¹ • sympPair (S.matrix z⁻¹))*powerDiag z (kinH d):=by
  unfold KinMatrixSeed.full sympPair
  let A:=powerDiag z (fun a=> -kinM a)
  let H:=powerDiag z (kinH d)
  let B:=S.matrix z⁻¹
  change (A*B*H)ᵀ*physicalChi*(A*B*H)=H*(z⁻¹ • (Bᵀ*physicalChi*B))*H
  have X:Aᵀ*physicalChi*A=z⁻¹ • physicalChi:=chi_power_support z Z
  calc
    _=H*(Bᵀ*(Aᵀ*physicalChi*A)*B)*H:=by
      rw [transpose_mul,transpose_mul,show Hᵀ=H from powerDiag_transpose _ _];noncomm_ring
    _=_:=by rw [X,Matrix.mul_smul,Matrix.smul_mul]

def kinHReal(d:ℝ)(i:Fin 4):ℝ:=![d/2,d/2+1,-d/2,1-d/2] i

theorem kinH_ofReal(d:ℝ)(i:Fin 4):((kinHReal d i:ℝ):ℂ)=kinH d i:=by
  fin_cases i <;>simp [kinHReal,kinH]

theorem seed_pair_power_entry {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ)(Z:z≠0)(i j:Fin 4):
    sympPair (S.full z) i j=
      z^((kinHReal d i+kinHReal d j-1:ℝ):ℂ)*sympPair (S.matrix z⁻¹) i j:=by
  rw [seed_pair_power_matrix S z Z]
  unfold powerDiag
  rw [mul_diagonal,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  rw [show ((kinHReal d i+kinHReal d j-1:ℝ):ℂ)=kinH d i+kinH d j-1 by push_cast;rw [kinH_ofReal,kinH_ofReal]]
  rw [cpow_sub _ _ Z,cpow_add _ _ Z,cpow_one,div_eq_mul_inv]
  ring

theorem seed_pair_even {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(i j:Fin 4):
    Function.Even (fun w=>sympPair (S.matrix w) i j):=by
  intro w
  have F:S.matrix (-w)=S.matrix w:=by
    ext a b
    exact congrFun ((S.colSeeds b).analytic.1 w) a
  change sympPair (S.matrix (-w)) i j=sympPair (S.matrix w) i j
  rw [F]

theorem seed_pair_analytic {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(i j:Fin 4):
    AnalyticAt ℂ (fun w=>sympPair (S.matrix w) i j) 0:=by
  unfold sympPair
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four]
  have A(a b:Fin 4):AnalyticAt ℂ (fun w=>S.matrix w a b) 0:=S.matrix_analytic a b
  fun_prop

#print axioms seed_pair_power_entry
#print axioms seed_pair_even
#print axioms seed_pair_analytic
end AdS5CFT4.Perturbative.QSC.MixedQ
