import AdS5CFT4.Perturbative.QSCKonishiNonintegerCharges
import AdS5CFT4.Perturbative.QSCAsymptoticLinearSolve

/-! At actual integer Konishi dimension the even
recursion is resonant in exactly two column jumps.
This is distinct from the ever-present odd difference
one. The real physical leading eigenbasis stays
invertible, permitting explicit Fredholm solvability. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

theorem actual_even_resonances(d:ℝ)(D:4<d)(n:ℕ)(N:0<n)(i j:Fin 4):
    kinH d i-2*(n:ℂ)=kinH d j ↔
      (i=0 ∧ j=2 ∧ d=2*(n:ℝ)) ∨
      (i=1 ∧ j=3 ∧ d=2*(n:ℝ)) ∨
      (i=0 ∧ j=3 ∧ d=2*(n:ℝ)+1) ∨
      (i=1 ∧ j=2 ∧ d=2*(n:ℝ)-1):=by
  have N1:(1:ℝ)≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  rw [Complex.ext_iff]
  fin_cases i <;> fin_cases j <;>
    norm_num [kinH,Complex.div_re,Complex.sub_re,Complex.add_re,Complex.mul_re,
      Complex.div_im,Complex.sub_im,Complex.add_im,Complex.mul_im] <;>
    first | constructor <;> intro H <;> linarith | linarith

theorem coeffOperator_diagonal_action(m h A R:Vec4)(C:Mat4)
    (E:exponentMatrix m A R*C=C*diagonal h)(z:ℂ):
    coeffOperator m A R z*C=C*diagonal (fun j=>z-h j):=by
  unfold coeffOperator
  rw [sub_mul,E]
  ext a j
  change (diagonal (fun _:Fin 4=>z)*C-C*diagonal h) a j=_
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_diagonal]
  ring

theorem coeffOperator_solve_coordinates(m h A R:Vec4)(C:Mat4)
    (N:det C≠0)(E:exponentMatrix m A R*C=C*diagonal h)(z:ℂ)(v b:Vec4):
    coeffOperator m A R z*ᵥv=b ↔
      ∀j,(z-h j)*(C⁻¹*ᵥv) j=(C⁻¹*ᵥb) j:=by
  have U:IsUnit (det C):=isUnit_iff_ne_zero.mpr N
  let y:=C⁻¹*ᵥv
  have V:C*ᵥy=v:=by unfold y;rw [mulVec_mulVec,mul_nonsing_inv _ U,one_mulVec]
  let D:=diagonal (fun j=>z-h j)
  have J:coeffOperator m A R z*ᵥv=C*ᵥ(D*ᵥy):=by
    rw [←V,mulVec_mulVec,coeffOperator_diagonal_action _ _ _ _ _ E,←mulVec_mulVec]
  constructor
  · intro H
    have K:=congrArg (fun w=>C⁻¹*ᵥw) (J.symm.trans H)
    rw [mulVec_mulVec,nonsing_inv_mul _ U,one_mulVec] at K
    intro j
    have W:=congrFun K j
    change (D*ᵥy) j=(C⁻¹*ᵥb) j at W
    rwa [mulVec_diagonal] at W
  · intro H
    have K:D*ᵥy=C⁻¹*ᵥb:=by
      funext j
      rw [mulVec_diagonal]
      exact H j
    rw [J,K,mulVec_mulVec,mul_nonsing_inv _ U,one_mulVec]

def resonantCoordinate(h:Vec4)(C:Mat4)(j:Fin 4)(b:Vec4)(α:ℂ):Vec4:=
  fun i=>if i=j then α else (C⁻¹*ᵥb) i/(h j-h i)

theorem coeffOperator_resonant_solvable(m h A R:Vec4)(C:Mat4)
    (N:det C≠0)(E:exponentMatrix m A R*C=C*diagonal h)(I0:Function.Injective h)(j:Fin 4)(b:Vec4):
    (∃v:Vec4,coeffOperator m A R (h j)*ᵥv=b) ↔ (C⁻¹*ᵥb) j=0:=by
  constructor
  · rintro ⟨v,V⟩
    have Z:=(coeffOperator_solve_coordinates m h A R C N E (h j) v b).mp V j
    simpa using Z.symm
  · intro B
    let y:=resonantCoordinate h C j b 0
    refine ⟨C*ᵥy,?_⟩
    apply (coeffOperator_solve_coordinates m h A R C N E (h j) _ b).mpr
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr N),one_mulVec]
    intro i
    unfold y resonantCoordinate
    split_ifs with H
    · subst i; simp [B]
    · field_simp [sub_ne_zero.mpr (fun Z=>H (I0 Z).symm)]

theorem coeffOperator_resonant_all(m h A R:Vec4)(C:Mat4)
    (N:det C≠0)(E:exponentMatrix m A R*C=C*diagonal h)(I0:Function.Injective h)(j:Fin 4)(b v:Vec4):
    coeffOperator m A R (h j)*ᵥv=b ↔
      (C⁻¹*ᵥb) j=0 ∧ ∃α:ℂ,v=C*ᵥresonantCoordinate h C j b α:=by
  rw [coeffOperator_solve_coordinates m h A R C N E (h j) v b]
  let y:=C⁻¹*ᵥv
  have U:IsUnit (det C):=isUnit_iff_ne_zero.mpr N
  have V:C*ᵥy=v:=by unfold y;rw [mulVec_mulVec,mul_nonsing_inv _ U,one_mulVec]
  constructor
  · intro H
    have J:=(H j).symm
    simp only [sub_self,zero_mul] at J
    refine ⟨J,y j,?_⟩
    have Y:y=resonantCoordinate h C j b (y j):=by
      funext i
      unfold resonantCoordinate
      split_ifs with W
      · subst i;rfl
      · exact (eq_div_iff (sub_ne_zero.mpr (fun Z=>W (I0 Z).symm))).mpr (by rw [mul_comm];exact H i)
    rw [←Y,V]
  · rintro ⟨B,α,V0⟩
    rw [V0,mulVec_mulVec,nonsing_inv_mul _ U,one_mulVec]
    intro i
    unfold resonantCoordinate
    split_ifs with W
    · subst i;simp [B]
    · field_simp [sub_ne_zero.mpr (fun Z=>W (I0 Z).symm)]

#print axioms actual_even_resonances
#print axioms coeffOperator_resonant_all
end AdS5CFT4.Perturbative.QSC.MixedQ
