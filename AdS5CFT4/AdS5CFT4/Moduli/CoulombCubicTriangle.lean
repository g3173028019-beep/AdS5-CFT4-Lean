import AdS5CFT4.Moduli.CoulombCubicSelection
import AdS5CFT4.Moduli.RootSpectrum
/-! An actual three-color, three-root interaction in the original
N=4 potential. The three vacuum positions are noncollinear;
every switched-on off-diagonal polarization is transverse to its
own physical W mass displacement. Nevertheless the closed root
triangle produces a nonzero cubic scalar interaction. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInteraction
open Matrix Finset
open scoped BigOperators Matrix
def triU:Color 3:=!![0,0,1;0,0,0;1,0,0]
def triV:Color 3:=!![0,1,0;1,0,1;0,1,0]
def triQ:Color 3:=!![0,1,0;-1,0,-1;0,1,0]
def triX:Positions 3:=fun a I=>
    if I=0 then if a=1 then 1 else 0 else if I=1 then if a=2 then 1 else 0 else 0
def triY:Scalars 3:=fun I=>if I=0 then triU else if I=2 then triV else 0
theorem triU_hermitian:triU.IsHermitian:=by
  unfold Matrix.IsHermitian
  ext a b
  fin_cases a <;>fin_cases b <;>norm_num [triU,Matrix.conjTranspose_apply]
theorem triV_hermitian:triV.IsHermitian:=by
  unfold Matrix.IsHermitian
  ext a b
  fin_cases a <;>fin_cases b <;>norm_num [triV,Matrix.conjTranspose_apply]
theorem triY_hermitian:HermitianScalars triY:=by
  intro I
  unfold triY;split_ifs
  · exact triU_hermitian
  · exact triV_hermitian
  · simp [Matrix.IsHermitian]
theorem actual_transverse_roots (a b:Fin 3):
    longitudinal (displacement triX a b) (fun I=>triY I a b)=0:=by
  fin_cases a <;>fin_cases b <;>norm_num [longitudinal,displacement,triX,triY,triU,triV,Fin.sum_univ_succ]
theorem actual_bracket_UV:bracket triU triV=triQ:=by
  ext a b;fin_cases a <;>fin_cases b <;>
    norm_num [bracket,triU,triV,triQ,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_succ]
theorem actual_bracket_VU:bracket triV triU= -triQ:=by
  rw [←actual_bracket_UV]
  unfold bracket
  abel
theorem actual_linear_02:linearBracket triX triY 0 2= -triQ:=by
  ext a b;fin_cases a <;>fin_cases b <;>
    norm_num [linearBracket_entry,displacement,triX,triY,triU,triV,triQ,Matrix.neg_apply]
theorem actual_linear_20:linearBracket triX triY 2 0=triQ:=by
  ext a b;fin_cases a <;>fin_cases b <;>
    norm_num [linearBracket_entry,displacement,triX,triY,triU,triV,triQ,Matrix.neg_apply]
theorem matrixCross_zero {N:ℕ}(A:Color N):matrixCross A 0=0:=by simp [matrixCross,pairRe]
theorem triangle_term (I J:Fin 6):
    matrixCross (linearBracket triX triY I J) (bracket (triY I) (triY J))=
      if I=0 then (if J=2 then (-4:ℝ) else 0) else if I=2 then (if J=0 then (-4:ℝ) else 0) else 0:=by
  by_cases hI:I=0
  · subst I
    by_cases hJ:J=2
    · subst J
      rw [actual_linear_02,show triY 0=triU by norm_num [triY],
        show triY 2=triV by norm_num [triY],actual_bracket_UV]
      norm_num [matrixCross,pairRe,triQ,Matrix.neg_apply,Fin.sum_univ_succ]
    · by_cases hJ0:J=0
      · subst J
        simp [bracket,matrixCross_zero]
      · rw [show triY J=0 by simp [triY,hJ,hJ0]]
        simp [bracket,matrixCross_zero,hJ]
  · by_cases hI2:I=2
    · subst I
      by_cases hJ:J=0
      · subst J
        rw [actual_linear_20,show triY 0=triU by norm_num [triY],
          show triY 2=triV by norm_num [triY],actual_bracket_VU]
        norm_num [matrixCross,pairRe,triQ,Matrix.neg_apply,Fin.sum_univ_succ]
      · by_cases hJ2:J=2
        · subst J
          norm_num [bracket,matrixCross_zero]
        · rw [show triY J=0 by simp [triY,hJ,hJ2]]
          norm_num [bracket,matrixCross_zero,hJ]
    · rw [show triY I=0 by simp [triY,hI,hI2]]
      simp [bracket,matrixCross_zero,hI,hI2]
theorem true_triangular_cubic:rawCubic triX triY= -8:=by
  unfold rawCubic
  simp_rw [triangle_term]
  norm_num [Fin.sum_univ_succ]
theorem actual_three_root_asymmetry (t:ℝ):
    scalarPotential 1 (shiftedScalars triX triY t)-
      scalarPotential 1 (shiftedScalars triX triY (-t))= -8*t^3:=by
  rw [actual_potential_polynomial 1 triX triY_hermitian,
      actual_potential_polynomial 1 triX triY_hermitian]
  unfold cubicCoefficient
  rw [true_triangular_cubic]
  norm_num
  ring
theorem actual_nonlinear_nonpairwise (t:ℝ)(tn:t≠0):
    scalarPotential 1 (shiftedScalars triX triY t)≠
      scalarPotential 1 (shiftedScalars triX triY (-t)):=by
  intro eq
  have h:=actual_three_root_asymmetry t
  rw [eq,sub_self] at h
  have n: -8*t^3≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 3 tn)
  exact n h.symm
#print axioms triY_hermitian
#print axioms actual_transverse_roots
#print axioms true_triangular_cubic
#print axioms actual_nonlinear_nonpairwise
end AdS5CFT4.Moduli.CoulombInteraction
