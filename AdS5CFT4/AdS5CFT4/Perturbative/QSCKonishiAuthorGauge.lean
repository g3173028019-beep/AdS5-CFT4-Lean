import AdS5CFT4.Perturbative.QSCKonishiLeftRightSource
import AdS5CFT4.Perturbative.QSCKonishiSymplecticTransfer

/-! The ancillary 1504.06640v3 uses A3=A4=1 and
A1=−A1A^1, A2=A2A^2, whereas our leading frame has
A1=A2=1. Their actual physical P data are related by a
constant invertible left-right preserving diagonal
gauge (not a different quantum-number assignment). -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
set_option backward.isDefEq.respectTransparency false

def authorA(d:ℝ):Vec4:=![-kinProducts d 0,kinProducts d 1,1,1]
def authorGaugeDiag(d:ℝ):Vec4:=![(-kinProducts d 0)⁻¹,(kinProducts d 1)⁻¹,kinProducts d 1,-kinProducts d 0]
def authorGauge(d:ℝ):Mat4:=diagonal (authorGaugeDiag d)

theorem kin_product1_ne(d:ℝ)(D:4<d):kinProducts d 1≠0:=by
  have A:(d:ℝ)^2-4≠0:=by nlinarith [sq_nonneg (d-4)]
  have C:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by linarith)
  have E:((d:ℂ)^2-4)≠0:=by exact_mod_cast A
  simp only [kinProducts,Matrix.cons_val_one,Matrix.cons_val_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (pow_ne_zero _ C)) E) (by norm_num)

theorem authorProducts(d:ℝ)(a:Fin 4):authorA d a*chiAction (authorA d) a=kinProducts d a:=by
  fin_cases a <;>simp [authorA,chiAction,kinProducts] <;>ring

theorem authorGauge_diag_ne(d:ℝ)(D:4<d)(a:Fin 4):authorGaugeDiag d a≠0:=by
  fin_cases a <;>simp [authorGaugeDiag,kin_product0_ne d D,kin_product1_ne d D]

theorem authorGauge_lead(d:ℝ)(D:4<d):authorGauge d*ᵥauthorA d=kinInputA d:=by
  funext a
  unfold authorGauge
  rw [mulVec_diagonal]
  fin_cases a <;>simp [authorGaugeDiag,authorA,kinInputA,kin_product0_ne d D,kin_product1_ne d D]

theorem authorGauge_det(d:ℝ)(D:4<d):det (authorGauge d)=1:=by
  unfold authorGauge
  rw [det_diagonal,Fin.prod_univ_four]
  change (-kinProducts d 0)⁻¹*(kinProducts d 1)⁻¹*kinProducts d 1*(-kinProducts d 0)=1
  have A:=kin_product0_ne d D
  have B:=kin_product1_ne d D
  field_simp

theorem authorGauge_symplectic(d:ℝ)(D:4<d):
    (authorGauge d)ᵀ*physicalChi*authorGauge d=physicalChi:=by
  ext i j
  unfold authorGauge
  rw [diagonal_transpose,mul_diagonal,diagonal_mul]
  fin_cases i <;>fin_cases j <;>
    simp [authorGaugeDiag,physicalChi,AdS5CFT4.Perturbative.QSC.chi,kin_product0_ne d D,kin_product1_ne d D] <;>
    field_simp [kin_product0_ne d D,kin_product1_ne d D]

theorem authorGauge_mixed_leading(d:ℝ)(D:4<d):authorGauge d*kinLeading (authorA d) d=kinLeading (kinInputA d) d:=by
  ext a i
  unfold authorGauge kinLeading
  rw [diagonal_mul]
  have F:=congrFun (authorGauge_lead d D) a
  unfold authorGauge at F
  rw [mulVec_diagonal] at F
  calc
    _=I*(authorGaugeDiag d a*authorA d a)/(kinH d i-kinM a):=by ring
    _=_:=by rw [F]

#print axioms authorGauge_lead
#print axioms authorGauge_symplectic
#print axioms authorGauge_mixed_leading
end AdS5CFT4.Perturbative.QSC.MixedQ
