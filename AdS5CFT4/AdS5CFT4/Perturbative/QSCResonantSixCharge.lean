import AdS5CFT4.Perturbative.QSCResonantLaurentDirection

/-! Literal selected Δ=6 resonant physical basis.
The i=0 column first resonates at k=3 with i=2.
The physical χ pairing of these two columns is zero,
while R·v0=1, so changing precisely the v2 direction
changes the resonance obstruction with nonzero slope. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

def resonanceA:Vec4:=kinInputA 6
def resonanceC:Mat4:=kinLeading resonanceA 6
def resonanceV:Vec4:=resonanceC.col 0
def resonanceW:Vec4:=resonanceC.col 2

theorem resonance_A_exact:resonanceA=![1,1,-36*I,-(20/3:ℂ)*I]:=by
  funext a
  fin_cases a <;> norm_num [resonanceA,kinInputA,kinProducts] <;> ring

theorem resonance_V_exact:resonanceV=![I,I/2,12,5/3]:=by
  funext a
  change I*resonanceA a/(kinH 6 0-kinM a)=_
  rw [resonance_A_exact]
  fin_cases a <;> norm_num [kinH,kinM] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq]

theorem resonance_W_exact:resonanceW=![-I/5,-I/4,-12,-10/3]:=by
  funext a
  change I*resonanceA a/(kinH 6 2-kinM a)=_
  rw [resonance_A_exact]
  fin_cases a <;> norm_num [kinH,kinM] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq]

theorem resonance_W_chi_V:(chiAction resonanceW)⬝ᵥresonanceV=0:=by
  rw [resonance_W_exact,resonance_V_exact]
  norm_num [chiAction,dotProduct,Fin.sum_univ_four] <;> ring

theorem resonance_C_det:det resonanceC≠0:=
  kin_leading_det_all _ _ 6 (by norm_num) (kinInputA_products 6)

theorem resonance_R_V:(chiAction resonanceA)⬝ᵥresonanceV=1:=
  kin_leading_pair_all _ _ 6 (by norm_num) (kinInputA_products 6) 0

theorem resonance_C_inverse_W:((resonanceC⁻¹)*ᵥresonanceW) 2=1:=by
  rw [resonanceW,←mulVec_single_one,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr resonance_C_det),one_mulVec]
  simp

theorem resonance_six_step:kinH 6 0-2*(3:ℂ)=kinH 6 2:=by norm_num [kinH]

theorem resonance_six_previous(n:ℕ)(N:0<n)(N1:n<3)(j:Fin 4):kinH 6 0-2*(n:ℂ)≠kinH 6 j:=by
  intro H
  have A:=(actual_even_resonances 6 (by norm_num) n N 0 j).mp H
  have B:n=1∨n=2:=by omega
  rcases B with B|B <;> subst n <;> norm_num at A

#print axioms resonance_W_chi_V
#print axioms resonance_six_previous
end AdS5CFT4.Perturbative.QSC.MixedQ
