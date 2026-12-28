import AdS5CFT4.Localization.MassCurvature
/-! # The actual zero-mode coupling-Laplacian kernel
The sign of the individual partial fraction is not fixed; Taylor estimates
are proved without assuming positivity or uniform convergence in x. -/
open Real Filter
noncomputable section
namespace AdS5CFT4.Localization.MassLaplacianKernel
open MassKernel MassCurvature

def J (x : ℝ) := (x^2*K2 x+3*x*K1 x)/16
def term (j : ℕ) (x : ℝ) := 3*(p j)^3*x^2*((p j)^2-x^2)/((p j)^2+x^2)^4

theorem term_eq (j : ℕ) (x : ℝ) : (x^2*b2 j x+3*x*b1 j x)/16=term j x := by
  have n := p_pos j
  have D : 0<(p j)^2+x^2 := by positivity
  unfold b1 b2 term;field_simp;ring

theorem term_bound (j : ℕ) (x : ℝ) :
    3*x^2/(p j)^3-15*x^4/(p j)^5 ≤ term j x ∧ term j x ≤ 3*x^2/(p j)^3 ∧
    term j x ≤ 3*x^2/(p j)^3-15*x^4/(p j)^5+42*x^6/(p j)^7 := by
  have n := p_pos j
  have D : 0<(p j)^2+x^2 := by positivity
  refine ⟨?_,?_,?_⟩ <;> rw [←sub_nonneg] <;> unfold term <;> field_simp <;> ring_nf <;> positivity

theorem as_sum (x : ℝ) : HasSum (fun j ↦term j x) (J x) := by
  have a1 (j : ℕ) : ‖b1 j x‖ ≤ 12*|x| *(1/p j^3) := (bound1 j x).trans_eq (by ring)
  have a2 (j : ℕ) : ‖b2 j x‖ ≤ 36*(1/p j^3) := (bound2 j x).trans_eq (by ring)
  have H1 : Summable (fun j ↦ b1 j x) :=
    ((sum_moment (by decide : 1<3)).mul_left (12*|x|)).of_norm_bounded a1
  have H2 : Summable (fun j ↦ b2 j x) :=
    ((sum_moment (by decide : 1<3)).mul_left 36).of_norm_bounded a2
  have H : HasSum (fun j ↦(x^2*b2 j x+3*x*b1 j x)/16) (J x) := ((H2.hasSum.mul_left (x^2)).add (H1.hasSum.mul_left (3*x))).div_const 16
  exact H.congr_fun (fun j ↦(term_eq j x).symm)

theorem bracket (x : ℝ) :
    3*x^2*moment 3-15*x^4*moment 5 ≤ J x ∧ J x ≤ 3*x^2*moment 3 ∧
    J x ≤ 3*x^2*moment 3-15*x^4*moment 5+42*x^6*moment 7 := by
  have A := (sum_moment (by decide : 1<3)).hasSum.mul_left (3*x^2)
  have B := (sum_moment (by decide : 1<5)).hasSum.mul_left (15*x^4)
  have C := (sum_moment (by decide : 1<7)).hasSum.mul_left (42*x^6)
  have H := as_sum x
  have low := hasSum_le (f:=fun j ↦ 3*x^2*(1/(p j)^3)-15*x^4*(1/(p j)^5)) (g:=fun j ↦term j x)
    (fun j ↦by simpa only [div_eq_mul_inv,one_mul] using (term_bound j x).1) (A.sub B) H
  have up := hasSum_le (f:=fun j ↦term j x) (g:=fun j ↦3*x^2*(1/(p j)^3))
    (fun j ↦by simpa only [div_eq_mul_inv,one_mul] using (term_bound j x).2.1) H A
  have high := hasSum_le (f:=fun j ↦term j x) (g:=fun j ↦3*x^2*(1/(p j)^3)-15*x^4*(1/(p j)^5)+42*x^6*(1/(p j)^7))
    (fun j ↦by simpa only [div_eq_mul_inv,one_mul] using (term_bound j x).2.2) H ((A.sub B).add C)
  exact ⟨low,up,high⟩
#print axioms bracket
end AdS5CFT4.Localization.MassLaplacianKernel
