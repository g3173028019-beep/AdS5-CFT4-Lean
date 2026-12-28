import AdS5CFT4.Perturbative.QSCResonantSymplecticResidual
import AdS5CFT4.Perturbative.QSCKonishiNonintegerCharges

/-! Actual leading exponent matrix in the physical
left-right source is shifted symplectic:
<Mx,y>+<x,My>=<x,y>. This gives the exact partner
selection rule on its true leading eigenbasis at
every Δ>4, including integer resonance points.
No particular numerical dimension is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

def kinPartner(i:Fin 4):Fin 4:=![3,2,1,0] i

theorem kinPartner_involution(i:Fin 4):kinPartner (kinPartner i)=i:=by fin_cases i <;>rfl

theorem kin_partner_sum(d:ℝ)(D:4<d)(i j:Fin 4):
    kinH d i+kinH d j=1 ↔ j=kinPartner i:=by
  rw [Complex.ext_iff]
  fin_cases i <;>fin_cases j <;>
    norm_num [kinH,kinPartner,Complex.div_re,Complex.sub_re,Complex.add_re,
      Complex.div_im,Complex.sub_im,Complex.add_im] <;> linarith

theorem kin_exponent_pair(A x y:Vec4):
    columnPair (exponentMatrix kinM A (chiAction A)*ᵥx) y+
    columnPair x (exponentMatrix kinM A (chiAction A)*ᵥy)=columnPair x y:=by
  simp [columnPair,exponentMatrix,kinM,chiAction,Matrix.mulVec,dotProduct,
    Matrix.add_apply,vecMulVec_apply,Fin.sum_univ_four]
  ring

theorem kin_leading_pair_support(A:Vec4)(d:ℝ)(D:4<d)(L:∀a,A a*chiAction A a=kinProducts d a)
    (i j:Fin 4)(J:j≠kinPartner i):
    columnPair ((kinLeading A d).col i) ((kinLeading A d).col j)=0:=by
  let C:=kinLeading A d
  let M:=exponentMatrix kinM A (chiAction A)
  have E:=kin_leading_matrix_all _ _ d D L
  have Vi:M*ᵥC.col i=(kinH d i) • C.col i:=leading_cols_eigen kinM (kinH d) A (chiAction A) C E i
  have Vj:M*ᵥC.col j=(kinH d j) • C.col j:=leading_cols_eigen kinM (kinH d) A (chiAction A) C E j
  have H:=kin_exponent_pair A (C.col i) (C.col j)
  change columnPair (M*ᵥC.col i) (C.col j)+columnPair (C.col i) (M*ᵥC.col j)=_ at H
  rw [Vi,Vj,columnPair_smul_left,columnPair_smul_right] at H
  have K:(kinH d i+kinH d j-1)*columnPair (C.col i) (C.col j)=0:=by linear_combination H
  exact (mul_eq_zero.mp K).resolve_left (sub_ne_zero.mpr (fun E=>
    J ((kin_partner_sum d D i j).mp E)))

theorem columnPair_mulVec_left(C:Mat4)(x y:Vec4):
    columnPair (C*ᵥx) y=∑j:Fin 4,x j*columnPair (C.col j) y:=by
  simp [columnPair,chiAction,mulVec,dotProduct,Fin.sum_univ_four,Matrix.col];ring

theorem columnPair_mulVec_right(C:Mat4)(x y:Vec4):
    columnPair x (C*ᵥy)=∑j:Fin 4,y j*columnPair x (C.col j):=by
  simp [columnPair,chiAction,mulVec,dotProduct,Fin.sum_univ_four,Matrix.col];ring

theorem kin_dual_partner_coefficient(A:Vec4)(d:ℝ)(D:4<d)(L:∀a,A a*chiAction A a=kinProducts d a)
    (i:Fin 4):
    ((kinLeading A d)⁻¹*ᵥA) (kinPartner i)*
      columnPair ((kinLeading A d).col (kinPartner i)) ((kinLeading A d).col i)=1:=by
  let C:=kinLeading A d
  let v:=C.col i
  let y:=C⁻¹*ᵥA
  have U:=isUnit_iff_ne_zero.mpr (kin_leading_det_all _ _ d D L)
  have V:C*ᵥy=A:=by unfold y;rw [mulVec_mulVec,mul_nonsing_inv _ U,one_mulVec]
  have H:columnPair A v=1:=kin_leading_pair_all _ _ d D L i
  rw [←V,columnPair_mulVec_left] at H
  rw [Finset.sum_eq_single (kinPartner i)] at H
  · exact H
  · intro j _ J
    have Z:i≠kinPartner j:=by
      intro K
      apply J
      rw [K,kinPartner_involution]
    rw [kin_leading_pair_support A d D L j i Z,mul_zero]
  · simp

theorem kin_resonant_source_slope(A:Vec4)(d:ℝ)(D:4<d)(L:∀a,A a*chiAction A a=kinProducts d a)
    (i j:Fin 4):
    ((kinLeading A d)⁻¹*ᵥ((kinLeading A d).col j+
      columnPair ((kinLeading A d).col j) ((kinLeading A d).col i) • A)) j=
      if j=kinPartner i then 2 else 1:=by
  let C:=kinLeading A d
  have E:((C⁻¹)*ᵥC.col j) j=1:=by
    rw [←mulVec_single_one,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (kin_leading_det_all _ _ d D L)),one_mulVec]
    simp
  rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change (C⁻¹*ᵥC.col j) j+columnPair (C.col j) (C.col i)*(C⁻¹*ᵥA) j=_
  rw [E]
  split_ifs with H
  · subst j
    rw [mul_comm,kin_dual_partner_coefficient A d D L i]
    norm_num
  · have J:i≠kinPartner j:=by intro K;apply H;rw [K,kinPartner_involution]
    rw [kin_leading_pair_support A d D L j i J,zero_mul,add_zero]

#print axioms kin_leading_pair_support
#print axioms kin_dual_partner_coefficient
#print axioms kin_resonant_source_slope
end AdS5CFT4.Perturbative.QSC.MixedQ
