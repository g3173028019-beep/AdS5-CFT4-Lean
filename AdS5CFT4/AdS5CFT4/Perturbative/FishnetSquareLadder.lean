import AdS5CFT4.Perturbative.FishnetLadderSource
import AdS5CFT4.Perturbative.FishnetDualTwoRows

/-! Independent original polylog ladder evaluation for the actual
four-loop square (p=1,2,3). The following three coefficient lists
are just finite evaluations of the source's original Eq.(2.9)
weighted by p!(p-1)!, not a determinant assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FishnetDual
open Real Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

def ladderOne(σ φ:ℝ):ℝ:=2*polyDiff σ φ 1-2*σ*polyDiff σ φ 0
def ladderTwo(σ φ:ℝ):ℝ:=12*polyDiff σ φ 3-12*σ*polyDiff σ φ 2+4*σ^2*polyDiff σ φ 1
def ladderThree(σ φ:ℝ):ℝ:=240*polyDiff σ φ 5-240*σ*polyDiff σ φ 4+
    96*σ^2*polyDiff σ φ 3-16*σ^3*polyDiff σ φ 2

theorem ladderOne_actual {σ:ℝ}(S:σ≤0)(φ:ℝ):ladderOne σ φ=pref σ φ*moment σ φ 0:=by
  have E:(∫r in Ioi (0:ℝ),2*polyDensity σ φ 1 r-2*σ*polyDensity σ φ 0 r)=ladderOne σ φ:=by
    rw [integral_sub ((polyDensity_L1 σ φ 1).const_mul 2) ((polyDensity_L1 σ φ 0).const_mul (2*σ)),
      integral_const_mul,integral_const_mul]
    unfold ladderOne polyDiff
    norm_num
  rw [←E]
  have Q:(fun r:ℝ=>2*polyDensity σ φ 1 r-2*σ*polyDensity σ φ 0 r)=
      fun r=>pref σ φ*row σ φ 0 (r-σ):=by
    funext r
    rw [←weighted_integrand]
    unfold polyDensity
    ring
  rw [Q,integral_const_mul,translate_row S]

theorem ladderTwo_actual {σ:ℝ}(S:σ≤0)(φ:ℝ):ladderTwo σ φ=pref σ φ*moment σ φ 1:=by
  have E:(∫r in Ioi (0:ℝ),2*polyDensity σ φ 3 r-6*σ*polyDensity σ φ 2 r+
        4*σ^2*polyDensity σ φ 1 r)=ladderTwo σ φ:=by
    have A:IntegrableOn (fun r:ℝ=>2*polyDensity σ φ 3 r-6*σ*polyDensity σ φ 2 r) (Ioi 0):=
      ((polyDensity_L1 σ φ 3).const_mul 2).sub ((polyDensity_L1 σ φ 2).const_mul (6*σ))
    rw [integral_add A ((polyDensity_L1 σ φ 1).const_mul (4*σ^2)),
      integral_sub ((polyDensity_L1 σ φ 3).const_mul 2) ((polyDensity_L1 σ φ 2).const_mul (6*σ)),
      integral_const_mul,integral_const_mul,integral_const_mul]
    unfold ladderTwo polyDiff
    norm_num
    ring
  rw [←E]
  have Q:(fun r:ℝ=>2*polyDensity σ φ 3 r-6*σ*polyDensity σ φ 2 r+
      4*σ^2*polyDensity σ φ 1 r)=fun r=>pref σ φ*row σ φ 1 (r-σ):=by
    funext r
    rw [←weighted_integrand]
    unfold polyDensity
    ring
  rw [Q,integral_const_mul,translate_row S]

theorem ladderThree_actual {σ:ℝ}(S:σ≤0)(φ:ℝ):ladderThree σ φ=pref σ φ*moment σ φ 2:=by
  have E:(∫r in Ioi (0:ℝ),2*polyDensity σ φ 5 r-10*σ*polyDensity σ φ 4 r+
        16*σ^2*polyDensity σ φ 3 r-8*σ^3*polyDensity σ φ 2 r)=ladderThree σ φ:=by
    have A:IntegrableOn (fun r:ℝ=>2*polyDensity σ φ 5 r-10*σ*polyDensity σ φ 4 r) (Ioi 0):=
      ((polyDensity_L1 σ φ 5).const_mul 2).sub ((polyDensity_L1 σ φ 4).const_mul (10*σ))
    have B:IntegrableOn (fun r:ℝ=>16*σ^2*polyDensity σ φ 3 r) (Ioi 0):=
      (polyDensity_L1 σ φ 3).const_mul _
    have C:IntegrableOn (fun r:ℝ=>2*polyDensity σ φ 5 r-10*σ*polyDensity σ φ 4 r+16*σ^2*polyDensity σ φ 3 r) (Ioi 0):=A.add B
    rw [integral_sub C ((polyDensity_L1 σ φ 2).const_mul (8*σ^3)),
      integral_add A B,integral_sub ((polyDensity_L1 σ φ 5).const_mul 2) ((polyDensity_L1 σ φ 4).const_mul (10*σ)),
      integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]
    unfold ladderThree polyDiff
    norm_num
    ring
  rw [←E]
  have Q:(fun r:ℝ=>2*polyDensity σ φ 5 r-10*σ*polyDensity σ φ 4 r+
      16*σ^2*polyDensity σ φ 3 r-8*σ^3*polyDensity σ φ 2 r)=fun r=>pref σ φ*row σ φ 2 (r-σ):=by
    funext r
    rw [←weighted_integrand]
    unfold polyDensity
    ring
  rw [Q,integral_const_mul,translate_row S]

def dFactor(σ φ:ℝ):ℝ:=(1-zLeft σ φ)*(1-zRight σ φ)/exp σ
def physicalSquare(σ φ:ℝ):ℝ:=(((1-zLeft σ φ)*(1-zRight σ φ))/(zLeft σ φ-zRight σ φ))^2*
    (Matrix.det !![ladderOne σ φ,ladderTwo σ φ;ladderTwo σ φ,ladderThree σ φ])/12

theorem physical_square_dictionary {σ φ:ℝ}(S:σ≤0)(F:φ≠0):
    physicalSquare σ φ=(dFactor σ φ)^2*dualRect σ φ 0:=by
  have D:zLeft σ φ-zRight σ φ≠0:=by
    intro J
    have E:=sub_eq_zero.mp J
    unfold zLeft zRight at E
    have W:exp (σ+φ)=exp (σ-φ):=neg_injective E
    have K:=Real.exp_injective W
    exact F (by linarith)
  unfold physicalSquare dFactor
  rw [ladderOne_actual S,ladderTwo_actual S,ladderThree_actual S,actual_two_row_hankel]
  simp only [Matrix.det_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  unfold normRect pref
  norm_num
  field_simp [D,(exp_pos σ).ne'] <;>ring

#print axioms ladderOne_actual
#print axioms ladderTwo_actual
#print axioms ladderThree_actual
#print axioms physical_square_dictionary
end AdS5CFT4.Perturbative.FishnetDual
