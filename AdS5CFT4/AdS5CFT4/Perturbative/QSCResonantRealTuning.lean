import AdS5CFT4.Perturbative.QSCResonantRealSolve
import AdS5CFT4.Perturbative.QSCKonishiLaurentReality

/-! The actual resonant source correction parameter
is purely imaginary in the chosen physical gauge.
Its Laurent direction (the opposite row reality
leading mixed eigenvector multiplied by that
parameter) preserves precisely the original
physical real/imaginary Laurent slice. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

theorem basis_coordinates_real(s:Vec4)(C:Mat4)(b:Vec4)(N:det C≠0)(Sign:RowSigns s)
    (H:∀a j,conj (C a j)= -s a*C a j)(B:∀a,conj (b a)= -s a*b a)(j:Fin 4):
    conj ((C⁻¹*ᵥb) j)=(C⁻¹*ᵥb) j:=by
  let y:=C⁻¹*ᵥb
  let y':Vec4:=fun a=>conj (y a)
  have U:=isUnit_iff_ne_zero.mpr N
  have Y:C*ᵥy=b:=by unfold y;rw [mulVec_mulVec,mul_nonsing_inv _ U,one_mulVec]
  have Y0:C*ᵥy'=b:=by
    funext a
    have E:=congrArg conj (congrFun Y a)
    change conj (∑i:Fin 4,C a i*y i)=conj (b a) at E
    simp_rw [map_sum,map_mul,H,B] at E
    have V:(∑i:Fin 4,-s a*C a i*conj (y i))= -s a*(∑i:Fin 4,C a i*conj (y i)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [V] at E
    exact mul_left_cancel₀ (neg_ne_zero.mpr (fun J=>by have H:=(Sign a).2;rw [J,zero_mul] at H;exact zero_ne_one H)) E
  have K:=congrArg (fun x=>C⁻¹*ᵥx) (Y0.trans Y.symm)
  rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ U,one_mulVec,one_mulVec] at K
  exact congrFun K j

theorem leading_obstruction_real {p:ℂ→Vec4}{d:ℝ}{i:Fin 4}{k:ℕ}
    (S:IntegerPacket p (kinInputA d) d k)(B:∀i,Reality (-kinRealitySign) (S i).B)
    (D:4<d)(PG:RealGerm kinRealitySign p)(j:Fin 4):
    conj (leadingObstruction (kinInputA d) d j (S i))=leadingObstruction (kinInputA d) d j (S i):=by
  let C:=kinLeading (kinInputA d) d
  let b:Vec4:= -I • (S i).rem 0
  have N:=kin_leading_det_all _ _ d D (kinInputA_products d)
  have Sign:=kinRealitySigns.1
  have H(a l:Fin 4):conj (C a l)= -kinRealitySign a*C a l:=
    kin_lead_reality kinRealitySign (kinInputA d) d (kinInputA_conj d) l 0 a
  have R:=chi_reality_germ kinRealitySign kinRealitySigns p PG
  have C0(a:Fin 4):conj ((S i).rem 0 a)=kinRealitySign a*(S i).rem 0 a:=
    rem_reality_zero (S i) Sign PG R (B i) kin_real_m (kin_real_h d i) a
  have B0(a:Fin 4):conj (b a)= -kinRealitySign a*b a:=by
    unfold b
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_neg,conj_I,neg_neg,C0]
    ring
  exact basis_coordinates_real kinRealitySign C b N Sign H B0 j

theorem resonantSlope_real(i j:Fin 4):conj (resonantSlope i j)=resonantSlope i j:=by
  unfold resonantSlope
  split_ifs <;>simp [conj_two_actual]

theorem tuned_parameter_imaginary {p:ℂ→Vec4}{d:ℝ}{k:ℕ}
    (S:IntegerPacket p (kinInputA d) d k)(B:∀i,Reality (-kinRealitySign) (S i).B)
    (D:4<d)(PG:RealGerm kinRealitySign p)(i j:Fin 4):
    conj (I*leadingObstruction (kinInputA d) d j (S i)/resonantSlope i j)=
      -(I*leadingObstruction (kinInputA d) d j (S i)/resonantSlope i j):=by
  simp only [div_eq_mul_inv,map_mul,map_inv₀,conj_I,leading_obstruction_real S B D PG,resonantSlope_real]
  ring

theorem resonant_shift_preserves_reality(g d:ℝ)(k:ℕ)(j:Fin 4)(f:Fin 4→ℂ→ℂ)(t:ℂ)
    (R:LaurentReality kinRealitySign f)(T:conj t= -t):
    LaurentReality kinRealitySign (integerLaurentShift g d (kinInputA d) k j f t):=by
  intro a w
  let W:Vec4:=(kinLeading (kinInputA d) d).col j
  have A:conj (W a)= -kinRealitySign a*W a:=
    kin_lead_reality kinRealitySign (kinInputA d) d (kinInputA_conj d) j 0 a
  unfold integerLaurentShift resonantLaurentDirection resonantLaurentCoeff
  simp only [map_add,map_mul,map_pow,div_eq_mul_inv,map_inv₀,conj_conj,kinM_as_int,
    cpow_intCast,map_zpow₀,conj_ofReal,Pi.smul_apply,smul_eq_mul,T]
  have E:conj ((kinLeading (kinInputA d) d).col j a)= -kinRealitySign a*(kinLeading (kinInputA d) d).col j a:=A
  rw [R a w,E]
  ring

#print axioms leading_obstruction_real
#print axioms tuned_parameter_imaginary
#print axioms resonant_shift_preserves_reality
end AdS5CFT4.Perturbative.QSC.MixedQ
