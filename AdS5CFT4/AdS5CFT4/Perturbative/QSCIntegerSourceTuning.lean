import AdS5CFT4.Perturbative.QSCIntegerLeadingSymplectic
import AdS5CFT4.Perturbative.QSCResonantLaurentDirection

/-! Generic actual resonance tuning: changing the
k-th physical Laurent coefficient in the resonant
leading eigenvector direction changes the genuine
Fredholm projection by i·t for nonpartner resonances
and 2i·t for partner resonances. The coefficient 2
is the original rank-one left-right term, not chosen. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

def leadingObstruction {p r:ℂ→Vec4}{m:Vec4}{h:ℂ}{v:Vec4}{k:ℕ}
    (A:Vec4)(d:ℝ)(j:Fin 4)(S:ColumnSeed p r m h v k):ℂ:=
    ((kinLeading A d)⁻¹*ᵥ(-I • S.rem 0)) j

def resonantSlope(i j:Fin 4):ℂ:=if j=kinPartner i then 2 else 1

theorem resonantSlope_ne(i j:Fin 4):resonantSlope i j≠0:=by unfold resonantSlope;split_ifs <;>norm_num

theorem generic_resonance_variation {p r:ℂ→Vec4}{A:Vec4}{d:ℝ}{i j:Fin 4}{k:ℕ}
    (S:ColumnSeed p r kinM (kinH d i) ((kinLeading A d).col i) k)
    (K:0<k)(D:4<d)(L:∀a,A a*chiAction A a=kinProducts d a)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(P0:p 0=A)(R0:r 0=chiAction A)
    (t:ℂ)(dp dr:ℂ→Vec4)(DP:EvenAnalytic dp)(DR:EvenAnalytic dr)
    (D0:dp 0=t • (kinLeading A d).col j)(D1:dr 0=chiAction (t • (kinLeading A d).col j)):
    leadingObstruction A d j (S.sourcePerturb dp dr P R DP DR)=
      leadingObstruction A d j S+I*t*resonantSlope i j:=by
  let C:=kinLeading A d
  let V:=C.col i
  let W:=C.col j
  let F:=W+columnPair W V • A
  have H:r 0⬝ᵥV=1:=by rw [R0];exact kin_leading_pair_all _ _ d D L i
  have C0:chiAction (t • W)=t • chiAction W:=by
    funext a
    fin_cases a <;>simp [chiAction,Pi.smul_apply,smul_eq_mul] <;>ring
  have E:dr 0⬝ᵥV=t*columnPair W V:=by
    rw [D1,C0,smul_dotProduct]
    rfl
  have M:(S.sourcePerturb dp dr P R DP DR).rem 0=S.rem 0-t • F:=by
    funext a
    rw [ColumnSeed.sourcePerturb_center S K dp dr P R DP DR a,P0,D0]
    change S.rem 0 a-(t • W) a*(r 0⬝ᵥV)-A a*(dr 0⬝ᵥV)=_
    rw [H,E]
    unfold F
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one]
    ring
  have J:(C⁻¹*ᵥF) j=resonantSlope i j:=kin_resonant_source_slope A d D L i j
  unfold leadingObstruction
  rw [M,smul_sub,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_smul,Pi.sub_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  have J0:((kinLeading A d)⁻¹*ᵥF) j=resonantSlope i j:=J
  rw [J0]
  ring

theorem generic_resonance_tuning {p r:ℂ→Vec4}{A:Vec4}{d:ℝ}{i j:Fin 4}{k:ℕ}
    (S:ColumnSeed p r kinM (kinH d i) ((kinLeading A d).col i) k)
    (K:0<k)(D:4<d)(L:∀a,A a*chiAction A a=kinProducts d a)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(P0:p 0=A)(R0:r 0=chiAction A)
    (E:kinH d i-2*(k:ℂ)=kinH d j)
    (NR:∀n:ℕ,0<n→n<k→∀b,kinH d i-2*(n:ℂ)≠kinH d b)
    (t:ℂ)(dp dr:ℂ→Vec4)(DP:EvenAnalytic dp)(DR:EvenAnalytic dr)
    (D0:dp 0=t • (kinLeading A d).col j)(D1:dr 0=chiAction (t • (kinLeading A d).col j)):
    Nonempty (ColumnSeed (sourceShift p dp k) (sourceShift r dr k) kinM (kinH d i) ((kinLeading A d).col i) (k+1)) ↔
      t=I*leadingObstruction A d j S/resonantSlope i j:=by
  let C:=kinLeading A d
  let p1:=sourceShift p dp k
  let r1:=sourceShift r dr k
  let T:=S.sourcePerturb dp dr P R DP DR
  have P1:=sourceShift_even p dp k P DP
  have R1:=sourceShift_even r dr k R DR
  have A1:p1 0=A:=by unfold p1;rw [sourceShift_zero _ _ _ K,P0]
  have B1:r1 0=chiAction A:=by unfold r1;rw [sourceShift_zero _ _ _ K,R0]
  have M:exponentMatrix kinM (p1 0) (r1 0)*C=C*diagonal (kinH d):=by
    rw [A1,B1];exact kin_leading_matrix_all _ _ d D L
  have C0:=kin_leading_det_all _ _ d D L
  have S0:∀n:ℕ,0<n→n<k→det (coeffOperator kinM (p1 0) (r1 0) (kinH d i-2*(n:ℂ)))≠0:=
    fun n N U=>coeffOperator_det _ _ _ _ _ C0 M _ (NR n N U)
  have H:Nonempty (ColumnSeed p1 r1 kinM (kinH d i) (C.col i) (k+1)) ↔ leadingObstruction A d j T=0:=by
    rw [seed_next_iff_actual_solve K T P1 R1 S0,E]
    exact coeffOperator_resonant_solvable _ _ _ _ _ C0 M (kinH_injective d D) j _
  rw [H,generic_resonance_variation S K D L P R P0 R0 t dp dr DP DR D0 D1]
  have J:=resonantSlope_ne i j
  constructor
  · intro E0
    apply (eq_div_iff J).mpr
    have V:=congrArg (fun z:ℂ=>I*z) E0
    change I*(leadingObstruction A d j S+I*t*resonantSlope i j)=I*0 at V
    rw [mul_add,←mul_assoc I (I*t),←mul_assoc I I,←pow_two,I_sq,neg_one_mul,mul_zero] at V
    linear_combination -V
  · intro E0
    rw [E0]
    field_simp [J]
    simp [I_sq]

#print axioms generic_resonance_variation
#print axioms generic_resonance_tuning
end AdS5CFT4.Perturbative.QSC.MixedQ
