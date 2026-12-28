import AdS5CFT4.Perturbative.QSCResonantSixPairShift
import AdS5CFT4.Perturbative.QSCResonantSixTuning

/-! At Δ=6 the simultaneous physical column jumps
0→2 and 1→3 have one common solvability condition.
The latter follows from the exact physical pairing
of the two original finite seeds, not from counting
the expected number of constraints. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

def resonanceV1:Vec4:=resonanceC.col 1
def resonanceW3:Vec4:=resonanceC.col 3

theorem resonance_V1_exact:resonanceV1=![I/2,I/3,9,4/3]:=by
  funext a
  change I*resonanceA a/(kinH 6 1-kinM a)=_
  rw [resonance_A_exact]
  fin_cases a <;> norm_num [kinH,kinM] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq]

theorem resonance_W3_exact:resonanceW3=![-I/4,-I/3,-18,-20/3]:=by
  funext a
  change I*resonanceA a/(kinH 6 3-kinM a)=_
  rw [resonance_A_exact]
  fin_cases a <;> norm_num [kinH,kinM] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq]

theorem resonance_C_exact:resonanceC=
    !![I,I/2,-I/5,-I/4; I/2,I/3,-I/4,-I/3; 12,9,-12,-18; 5/3,4/3,-10/3,-20/3]:=by
  ext a j
  fin_cases j
  · change resonanceV a=_
    rw [resonance_V_exact]
    fin_cases a <;>rfl
  · change resonanceV1 a=_
    rw [resonance_V1_exact]
    fin_cases a <;>rfl
  · change resonanceW a=_
    rw [resonance_W_exact]
    fin_cases a <;>rfl
  · change resonanceW3 a=_
    rw [resonance_W3_exact]
    fin_cases a <;>rfl

theorem resonance_pair_left(y:Vec4):columnPair (resonanceC*ᵥy) resonanceV1=(-7/20:ℂ)*I*y 2:=by
  rw [resonance_C_exact,resonance_V1_exact]
  simp [columnPair,chiAction,dotProduct,mulVec,Fin.sum_univ_four]
  ring_nf

theorem resonance_pair_right(y:Vec4):columnPair resonanceV (resonanceC*ᵥy)=(-5/4:ℂ)*I*y 3:=by
  rw [resonance_C_exact,resonance_V_exact]
  simp [columnPair,chiAction,dotProduct,mulVec,Fin.sum_univ_four]
  ring_nf

theorem six_paired_obstruction {p:ℂ→Vec4}
    (S:SixSeed p (fun w=>chiAction (p w)) 3)
    (T:ColumnSeed p (fun w=>chiAction (p w)) kinM (kinH 6 1) resonanceV1 3):
    (resonanceC⁻¹*ᵥ(-I • T.rem 0)) 3=(-7/25:ℂ)*sixObstruction S:=by
  have H:=actual_six_pair_compatibility S T
  have U:=isUnit_iff_ne_zero.mpr resonance_C_det
  have E:S.rem 0=resonanceC*ᵥ(resonanceC⁻¹*ᵥS.rem 0):=by rw [mulVec_mulVec,mul_nonsing_inv _ U,one_mulVec]
  have J:T.rem 0=resonanceC*ᵥ(resonanceC⁻¹*ᵥT.rem 0):=by rw [mulVec_mulVec,mul_nonsing_inv _ U,one_mulVec]
  rw [E,J,resonance_pair_left,resonance_pair_right] at H
  unfold sixObstruction
  simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  linear_combination (4/5:ℂ)*H

#print axioms resonance_pair_left
#print axioms six_paired_obstruction
end AdS5CFT4.Perturbative.QSC.MixedQ
