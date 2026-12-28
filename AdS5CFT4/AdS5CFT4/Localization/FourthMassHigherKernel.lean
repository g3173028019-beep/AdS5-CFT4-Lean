import AdS5CFT4.SUSY.FourthMassTaylor
/-! # Two additional global Barnes fourth-insertion bands
The exact rational K'' partial fractions give global lower/upper
bounds through powers x⁶ and x⁸. All mode sums are absolutely
summable for every fixed x, not confined to the formal Taylor disk. -/
open Real
noncomputable section
namespace AdS5CFT4.Localization.FourthMassHigher
open MassKernel MassCurvature
open AdS5CFT4.SUSY.SphereFourth

theorem mode_higher(j:ℕ)(x:ℝ):
    12/p j^3-120*x^2/p j^5+420*x^4/p j^7-1008*x^6/p j^9 ≤ b2 j x ∧
    b2 j x ≤ 12/p j^3-120*x^2/p j^5+420*x^4/p j^7-1008*x^6/p j^9+1980*x^8/p j^11:=by
  have P:=p_pos j
  have D:0<(p j)^2+x^2:=by positivity
  refine ⟨?_,?_⟩ <;> rw [←sub_nonneg] <;> unfold b2 <;> field_simp [P.ne',D.ne'] <;> ring_nf <;> positivity
theorem kernel_higher(x:ℝ):
    12*moment 3-120*x^2*moment 5+420*x^4*moment 7-1008*x^6*moment 9 ≤ K2 x ∧
    K2 x ≤ 12*moment 3-120*x^2*moment 5+420*x^4*moment 7-1008*x^6*moment 9+1980*x^8*moment 11:=by
  let F(j:ℕ):ℝ:=12*(1/p j^3)-120*x^2*(1/p j^5)+420*x^4*(1/p j^7)-1008*x^6*(1/p j^9)
  have T:=((((sum_moment (by decide:1<3)).hasSum.mul_left (12:ℝ)).sub
      ((sum_moment (by decide:1<5)).hasSum.mul_left (120*x^2))).add
      ((sum_moment (by decide:1<7)).hasSum.mul_left (420*x^4))).sub
      ((sum_moment (by decide:1<9)).hasSum.mul_left (1008*x^6))
  have U:=T.add ((sum_moment (by decide:1<11)).hasSum.mul_left (1980*x^8))
  have B(j:ℕ):‖b2 j x‖ ≤ 36*(1/(p j)^3):=(bound2 j x).trans_eq (by ring)
  have H:Summable (fun j↦b2 j x):=(Summable.of_nonneg_of_le (fun j↦norm_nonneg _) B ((sum_moment (by decide:1<3)).mul_left 36)).of_norm
  exact ⟨hasSum_le (fun j↦by simpa only [div_eq_mul_inv,one_mul] using (mode_higher j x).1) T H.hasSum,
    hasSum_le (fun j↦by simpa only [div_eq_mul_inv,one_mul] using (mode_higher j x).2) H.hasSum U⟩
#print axioms kernel_higher
end AdS5CFT4.Localization.FourthMassHigher
