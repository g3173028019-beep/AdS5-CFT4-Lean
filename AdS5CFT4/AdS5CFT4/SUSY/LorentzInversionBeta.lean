import AdS5CFT4.SUSY.BetaContourProfile
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual real positive beta densities in logit coordinates.
The logistic Jacobian is the already verified Euler pullback
for general positive exponents. An integrated HasSum lemma
for nonnegative terms bounded by an integrable pointwise sum
will justify both infinite termwise exchanges of the selected
Lorentzian inversion integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion
open Real MeasureTheory Filter Finset
open BetaContour

def rho(a b x:ℝ):ℝ:=sigmoid x^a*(1-sigmoid x)^b
def betaMass(a b:ℝ):ℝ:=Gamma a*Gamma b/Gamma (a+b)

theorem rho_pos(a b x:ℝ):0<rho a b x:=by
 unfold rho
 exact mul_pos (rpow_pos_of_pos (sigmoid_pos x) a)
  (rpow_pos_of_pos (sub_pos.mpr (sigmoid_lt_one x)) b)

lemma rho_cast(a b x:ℝ):(rho a b x:ℂ)=profile a b x:=by
 unfold rho profile L X Y
 rw [rpow_def_of_pos (sigmoid_pos x),rpow_def_of_pos (sub_pos.mpr (sigmoid_lt_one x)),
  ←exp_add,Complex.ofReal_exp]
 push_cast
 rfl
theorem rho_int{a b:ℝ}(ha:0<a)(hb:0<b):Integrable (rho a b):=by
 apply (ip ha hb).re.congr
 filter_upwards with x
 change (profile a b x).re=rho a b x
 rw [←rho_cast,Complex.ofReal_re]
theorem rho_mass{a b:ℝ}(ha:0<a)(hb:0<b):(∫x,rho a b x)=betaMass a b:=by
 have A:=integral_profile ha hb
 have H:=congrArg Complex.re A
 have T:(∫x,(profile a b x).re)=(∫x,profile a b x).re:=integral_re (ip ha hb)
 rw [←T] at H
 simp_rw [←rho_cast,Complex.ofReal_re] at H
 exact H

lemma positive_hasSum_integral{F:ℕ→ℝ→ℝ}{g:ℝ→ℝ}
 (hF:∀n,Integrable (F n))(hg:Integrable g)
 (hn:∀n x,0≤F n x)(hs:∀x,HasSum (fun n=>F n x) (g x)):
 HasSum (fun n=>∫x,F n x) (∫x,g x):=by
 have S:Summable (fun n:ℕ=>∫x,F n x):=by
  apply summable_of_sum_le (c:=∫x,g x)
  · intro n;exact integral_nonneg (hn n)
  · intro s
    rw [←integral_finsetSum s (fun n _=>hF n)]
    apply integral_mono (integrable_finsetSum _ (fun n _=>hF n)) hg
    intro x
    rw [←(hs x).tsum_eq]
    exact (hs x).summable.sum_le_tsum _ (fun n _=>hn n x)
 have N:Summable (fun n:ℕ=>∫x,‖F n x‖):=by
  apply S.congr
  intro n
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (hn n _)]
 have J:=hasSum_integral_of_summable_integral_norm hF N
 simp_rw [(hs _).tsum_eq] at J
 exact J

#print axioms rho_cast
#print axioms rho_int
#print axioms rho_mass
#print axioms positive_hasSum_integral
end AdS5CFT4.SUSY.LorentzInversion
