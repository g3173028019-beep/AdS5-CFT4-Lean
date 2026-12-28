import AdS5CFT4.Localization.CuspLadderExactGround
/-! Quotient by the actual positive zero-angle wave; no projected
eigenfunction assumption. Its logarithmic derivative exactly intertwines
the first-order fluctuation with the weighted derivative. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

lemma ground_lower_pos(v x:ℝ)(V:0 ≤ v)(X:0 ≤ x):
    exp (-v*x) ≤ (ground v x)^2:=by
  have H:cosh (x/2) ≤ exp (x/2):=by
    rw [cosh_eq]
    have T:=exp_le_exp.mpr (show -(x/2) ≤ x/2 by linarith)
    linarith
  have J:=log_le_log (cosh_pos _) H
  rw [log_exp] at J
  unfold ground
  rw [←Real.exp_nat_mul]
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg V (sub_nonneg.mpr J)]
lemma ground_lower_neg(v x:ℝ)(V:0 ≤ v)(X:x ≤ 0):
    exp (v*x) ≤ (ground v x)^2:=by
  have H:=ground_lower_pos v (-x) V (by linarith)
  rw [ground_even] at H
  convert H using 2 <;>ring

def residual(v:ℝ)(F:Trial)(x:ℝ):ℝ:=F.v x+q v x*F.f x
def difference(v:ℝ)(F:Trial)(x:ℝ):ℝ:=F.f x-F.f 0*ground v x
def quotient(v:ℝ)(F:Trial)(x:ℝ):ℝ:=F.f x/ground v x-F.f 0
def quotient1(v:ℝ)(F:Trial)(x:ℝ):ℝ:=residual v F x/ground v x

lemma quotient_jet(v:ℝ)(F:Trial)(x:ℝ):HasDerivAt (quotient v F) (quotient1 v F x) x:=by
  unfold quotient quotient1 residual
  have A:=(F.jet x).div (ground_deriv v x) (ground_positive v x).ne'
  apply (A.sub_const _).congr_deriv
  field_simp [(ground_positive v x).ne']
  <;>ring

lemma quotient_zero(v:ℝ)(F:Trial):quotient v F 0=0:=by
  simp [quotient,ground]

lemma quotient_bound(v:ℝ)(F:Trial)(x:ℝ):
    (ground v x)^2*(quotient v F x)^2=(difference v F x)^2:=by
  unfold quotient difference
  field_simp [(ground_positive v x).ne']
  <;>ring
lemma quotient1_bound(v:ℝ)(F:Trial)(x:ℝ):
    (ground v x)^2*(quotient1 v F x)^2=(residual v F x)^2:=by
  unfold quotient1
  field_simp [(ground_positive v x).ne']

lemma difference_L1(v:ℝ)(V:0 < v)(F:Trial):Integrable (fun x=>(difference v F x)^2):=by
  have C:Continuous F.f:=continuous_iff_continuousAt.mpr (fun x=>(F.jet x).continuousAt)
  have D:Continuous (difference v F):=C.sub ((ground_cont v).const_mul _)
  apply ((F.norm_L1.add ((ground_integrable v V).const_mul ((F.f 0)^2))).const_mul 2).mono'
    (D.pow 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (F.f x-F.f 0*ground v x)^2 ≤ 2*(F.f x^2+(F.f 0)^2*(ground v x)^2)
  nlinarith [sq_nonneg (F.f x+F.f 0*ground v x)]

lemma residual_L1(v:ℝ)(V:0 ≤ v)(F:Trial):Integrable (fun x=>(residual v F x)^2):=by
  have C:Continuous F.f:=continuous_iff_continuousAt.mpr (fun x=>(F.jet x).continuousAt)
  have D:Measurable F.v:=by rw [show F.v=deriv F.f from funext (fun x=>(F.jet x).deriv.symm)];exact measurable_deriv _
  have M:Measurable (residual v F):=D.add ((q_cont v).measurable.mul C.measurable)
  apply ((F.kinetic_L1.add (F.norm_L1.const_mul ((v/2)^2))).const_mul 2).mono'
    (M.pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (F.v x+q v x*F.f x)^2 ≤ 2*(F.v x^2+(v/2)^2*F.f x^2)
  have E:=pow_le_pow_left₀ (abs_nonneg _) (q_abs_bound V x) 2
  rw [sq_abs] at E
  have J:=mul_le_mul_of_nonneg_right E (sq_nonneg (F.f x))
  nlinarith only [J,sq_nonneg (F.v x-q v x*F.f x)]

#print axioms quotient_jet
#print axioms difference_L1
#print axioms residual_L1
end AdS5CFT4.Localization.LadderFinite
