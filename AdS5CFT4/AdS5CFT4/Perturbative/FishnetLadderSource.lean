import AdS5CFT4.Perturbative.FishnetDualMoments

/-! Actual negative-real polylog integral and difference of its two
independent conformal variables. Source 2105.10514 Eqs.(2.9),(2.10),
(2.15),(2.21). We verify the genuine change-of-variable to the
cosh weight, retaining normalization and absolute convergence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FishnetDual
open Real Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

def zLeft(σ φ:ℝ):ℝ:=-exp (σ+φ)
def zRight(σ φ:ℝ):ℝ:=-exp (σ-φ)
def delta(σ φ r:ℝ):ℝ:=zLeft σ φ/(exp r-zLeft σ φ)-zRight σ φ/(exp r-zRight σ φ)
def polyDensity(σ φ:ℝ)(j:ℕ)(r:ℝ):ℝ:=r^j*delta σ φ r
def polyDiff(σ φ:ℝ)(j:ℕ):ℝ:=(∫r in Ioi (0:ℝ),polyDensity σ φ j r)/(Nat.factorial j:ℝ)
def pref(σ φ:ℝ):ℝ:=(zLeft σ φ-zRight σ φ)/(2*exp σ)

theorem left_neg(σ φ:ℝ):zLeft σ φ<0:=by unfold zLeft;exact neg_lt_zero.mpr (exp_pos _)
theorem right_neg(σ φ:ℝ):zRight σ φ<0:=by unfold zRight;exact neg_lt_zero.mpr (exp_pos _)

theorem delta_literal(σ φ r:ℝ):delta σ φ r=
    (zLeft σ φ-zRight σ φ)*exp r/((exp r-zLeft σ φ)*(exp r-zRight σ φ)):=by
  have L:0<exp r-zLeft σ φ:=sub_pos.mpr ((left_neg σ φ).trans (exp_pos r))
  have R:0<exp r-zRight σ φ:=sub_pos.mpr ((right_neg σ φ).trans (exp_pos r))
  unfold delta
  field_simp [L.ne',R.ne'] <;>ring

theorem delta_bound(σ φ r:ℝ):|delta σ φ r|≤|zLeft σ φ-zRight σ φ| *exp (-r):=by
  have L:exp r≤exp r-zLeft σ φ:=by linarith [left_neg σ φ]
  have R:exp r≤exp r-zRight σ φ:=by linarith [right_neg σ φ]
  have D:0<(exp r-zLeft σ φ)*(exp r-zRight σ φ):=mul_pos ((exp_pos r).trans_le L) ((exp_pos r).trans_le R)
  rw [delta_literal,abs_div,abs_of_pos D,abs_mul,abs_of_pos (exp_pos r),exp_neg]
  apply (div_le_iff₀ D).2
  have E:(exp r)^2≤(exp r-zLeft σ φ)*(exp r-zRight σ φ):=by
    rw [pow_two];exact mul_le_mul L R (exp_pos _).le ((exp_pos _).le.trans L)
  calc _=|zLeft σ φ-zRight σ φ| *(exp r)⁻¹*(exp r)^2:=by field_simp [(exp_pos r).ne'] <;>ring
       _≤_:=mul_le_mul_of_nonneg_left E (by positivity)

theorem polyDensity_L1(σ φ:ℝ)(j:ℕ):IntegrableOn (polyDensity σ φ j) (Ioi 0):=by
  have F:IntegrableOn (fun r:ℝ=>|zLeft σ φ-zRight σ φ| *(r^j*exp (-r))) (Ioi 0):=
    (gamma_poly_L1 j).const_mul _
  have C:Continuous (polyDensity σ φ j):=by
    unfold polyDensity delta
    apply (continuous_id.pow j).mul
    apply Continuous.sub
    · apply continuous_const.div₀ (Real.continuous_exp.sub continuous_const)
      exact fun r=>(sub_pos.mpr ((left_neg σ φ).trans (exp_pos r))).ne'
    · apply continuous_const.div₀ (Real.continuous_exp.sub continuous_const)
      exact fun r=>(sub_pos.mpr ((right_neg σ φ).trans (exp_pos r))).ne'
  apply F.mono' C.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r H
  unfold polyDensity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg H.le _)]
  calc _≤r^j*(|zLeft σ φ-zRight σ φ| *exp (-r)):=mul_le_mul_of_nonneg_left (delta_bound _ _ _) (pow_nonneg H.le _)
       _=_:=by ring

theorem exp_pair(a b:ℝ):exp a+exp b=2*exp ((a+b)/2)*cosh ((a-b)/2):=by
  rw [cosh_eq]
  have E:exp ((a+b)/2)*exp ((a-b)/2)=exp a:=by rw [←exp_add];congr 1;ring
  have F:exp ((a+b)/2)*exp (-((a-b)/2))=exp b:=by rw [←exp_add];congr 1;ring
  linarith

theorem denominator_identity(σ φ r:ℝ):
    (exp r-zLeft σ φ)*(exp r-zRight σ φ)=4*exp (r+σ)*denominator φ (r-σ):=by
  unfold zLeft zRight denominator
  rw [sub_neg_eq_add,sub_neg_eq_add,exp_pair r (σ+φ),exp_pair r (σ-φ)]
  have E:exp ((r+ (σ+φ))/2)*exp ((r+(σ-φ))/2)=exp (r+σ):=by
    rw [←exp_add];congr 1;ring
  rw [show (r-(σ+φ))/2=(r-σ-φ)/2 by ring,
    show (r-(σ-φ))/2=(r-σ+φ)/2 by ring]
  rw [show 2*exp ((r+(σ+φ))/2)*cosh ((r-σ-φ)/2)*
      (2*exp ((r+(σ-φ))/2)*cosh ((r-σ+φ)/2))=
      4*(exp ((r+(σ+φ))/2)*exp ((r+(σ-φ))/2))*
      (cosh ((r-σ+φ)/2)*cosh ((r-σ-φ)/2)) by ring,E]

theorem delta_cosh(σ φ r:ℝ):delta σ φ r=pref σ φ/(2*denominator φ (r-σ)):=by
  rw [delta_literal,denominator_identity,exp_add]
  unfold pref
  field_simp [(exp_pos r).ne',(exp_pos σ).ne',(denominator_pos _ _).ne'] <;>ring

theorem weighted_integrand(σ φ:ℝ)(k:ℕ)(r:ℝ):
    2*(r-σ)*(r*(r-2*σ))^k*delta σ φ r=pref σ φ*row σ φ k (r-σ):=by
  rw [delta_cosh]
  unfold row
  rw [show (r-σ)^2-σ^2=r*(r-2*σ) by ring]
  ring

theorem translate_row {σ:ℝ}(S:σ≤0)(φ:ℝ)(k:ℕ):
    (∫r in Ioi (0:ℝ),row σ φ k (r-σ))=moment σ φ k:=by
  unfold moment
  rw [abs_of_nonpos S,←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioi]
  have E:(Ioi (0:ℝ)).indicator (fun r=>row σ φ k (r-σ))=
      fun r=>(Ioi (-σ)).indicator (row σ φ k) (r-σ):=by
    funext r
    by_cases H:0<r
    · rw [indicator_of_mem H,indicator_of_mem (show -σ<r-σ by linarith)]
    · rw [indicator_of_notMem H,indicator_of_notMem (show ¬ -σ<r-σ by linarith)]
  rw [E,integral_sub_right_eq_self]

#print axioms polyDensity_L1
#print axioms weighted_integrand
#print axioms translate_row
end AdS5CFT4.Perturbative.FishnetDual
