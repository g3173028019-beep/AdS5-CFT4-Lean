import AdS5CFT4.Perturbative.QSCIntegerLeadingSymplectic

/-! True symplectic pairing reads only the partner
coordinate of the actual leading eigenbasis. Thus
one vanishing projected residual is sufficient for
a simultaneous even-dimension paired resonance if
the actual sum of pair residuals vanishes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

theorem kin_pair_left_coordinate(A:Vec4)(d:ℝ)(D:4<d)(L:∀a,A a*chiAction A a=kinProducts d a)
    (y:Vec4)(i:Fin 4):
    columnPair ((kinLeading A d)*ᵥy) ((kinLeading A d).col i)=
      y (kinPartner i)*columnPair ((kinLeading A d).col (kinPartner i)) ((kinLeading A d).col i):=by
  rw [columnPair_mulVec_left,Finset.sum_eq_single (kinPartner i)]
  · intro j _ J
    have Z:i≠kinPartner j:=by intro E;apply J;rw [E,kinPartner_involution]
    rw [kin_leading_pair_support A d D L j i Z,mul_zero]
  · simp

theorem kin_pair_right_coordinate(A:Vec4)(d:ℝ)(D:4<d)(L:∀a,A a*chiAction A a=kinProducts d a)
    (y:Vec4)(i:Fin 4):
    columnPair ((kinLeading A d).col i) ((kinLeading A d)*ᵥy)=
      y (kinPartner i)*columnPair ((kinLeading A d).col i) ((kinLeading A d).col (kinPartner i)):=by
  rw [columnPair_mulVec_right,Finset.sum_eq_single (kinPartner i)]
  · intro j _ J
    rw [kin_leading_pair_support A d D L i j J,mul_zero]
  · simp

theorem kin_pair_partner_ne(A:Vec4)(d:ℝ)(D:4<d)(L:∀a,A a*chiAction A a=kinProducts d a)(i:Fin 4):
    columnPair ((kinLeading A d).col i) ((kinLeading A d).col (kinPartner i))≠0:=by
  intro H
  have J:=kin_dual_partner_coefficient A d D L i
  rw [columnPair_skew _ ((kinLeading A d).col i),H,neg_zero,mul_zero] at J
  exact zero_ne_one J

theorem kin_paired_residual_implication(A:Vec4)(d:ℝ)(D:4<d)(L:∀a,A a*chiAction A a=kinProducts d a)
    (x y:Vec4)
    (H:columnPair x ((kinLeading A d).col 1)+columnPair ((kinLeading A d).col 0) y=0)
    (N:((kinLeading A d)⁻¹*ᵥ(-I • x)) 2=0):
    ((kinLeading A d)⁻¹*ᵥ(-I • y)) 3=0:=by
  let C:=kinLeading A d
  have U:=isUnit_iff_ne_zero.mpr (kin_leading_det_all _ _ d D L)
  have X:x=C*ᵥ(C⁻¹*ᵥx):=by rw [mulVec_mulVec,mul_nonsing_inv _ U,one_mulVec]
  have Y:y=C*ᵥ(C⁻¹*ᵥy):=by rw [mulVec_mulVec,mul_nonsing_inv _ U,one_mulVec]
  have H0:columnPair (C*ᵥ(C⁻¹*ᵥx)) (C.col 1)+columnPair (C.col 0) (C*ᵥ(C⁻¹*ᵥy))=0:=by
    rw [←X,←Y];exact H
  rw [kin_pair_left_coordinate A d D L,kin_pair_right_coordinate A d D L] at H0
  change (C⁻¹*ᵥx) 2*columnPair (C.col 2) (C.col 1)+(C⁻¹*ᵥy) 3*columnPair (C.col 0) (C.col 3)=0 at H0
  have N0:(C⁻¹*ᵥx) 2=0:=by
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at N
    exact (mul_eq_zero.mp N).resolve_left (neg_ne_zero.mpr I_ne_zero)
  rw [N0,zero_mul,zero_add] at H0
  have N1:columnPair (C.col 0) (C.col 3)≠0:=kin_pair_partner_ne A d D L 0
  have Z:((C⁻¹)*ᵥy) 3=0:=(mul_eq_zero.mp H0).resolve_right N1
  rw [mulVec_smul,Pi.smul_apply,Z,smul_zero]

#print axioms kin_paired_residual_implication
end AdS5CFT4.Perturbative.QSC.MixedQ
