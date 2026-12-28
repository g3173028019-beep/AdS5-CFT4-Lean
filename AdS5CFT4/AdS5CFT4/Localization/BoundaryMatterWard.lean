import AdS5CFT4.Localization.BoundaryMatterMeasure
/-! Genuine physical coupling derivatives of the entire positive
hemisphere measurement for fixed boundary matter weight. Waddell
Eq.6.9–6.12 supplies the physical displacement/BOE Ward dictionary;
actual differentiation and exact normalized moments are derived. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter

def β(s:ℝ):ℝ:=4*π^2*exp (-s)
def F(W:Weight)(s:ℝ):ℝ:= -log (part W (β s))-log (β s)/4
def F1(W:Weight)(s:ℝ):ℝ:=1/4-β s*mean W (β s)
def F2(W:Weight)(s:ℝ):ℝ:=β s*mean W (β s)-(β s)^2*variance W (β s)
def rhoPlus(W:Weight)(s:ℝ):ℝ:=8*(1/4-iteratedDeriv 2 (F W) s-deriv (F W) s)
def rhoMinus(W:Weight)(s:ℝ):ℝ:=8*(1/4-iteratedDeriv 2 (F W) s+deriv (F W) s)
def ratioD(W:Weight)(s:ℝ):ℝ:=1-4*iteratedDeriv 2 (F W) s

theorem β_pos(s:ℝ):0<β s:=by unfold β;positivity
theorem β_D(s:ℝ):HasDerivAt β (-β s) s:=by
  unfold β
  convert (((hasDerivAt_id' s).neg.exp).const_mul (4*π^2)) using 1
  simp only [Pi.neg_apply,id_eq] <;> ring
theorem β_log(s:ℝ):log (β s)=log (4*π^2)-s:=by unfold β;rw [log_mul (by positivity) (exp_pos _).ne',log_exp];ring

theorem F_cgf(W:Weight)(s y:ℝ):
    F W y= -cgf X (μ W (β s)) (β s-β y)+y/4-log (4*π^2)/4:=by
  unfold F cgf
  rw [shifted_mgf,sub_sub_cancel,β_log]
  ring

theorem cgf_first(W:Weight)(s y:ℝ):
    HasDerivAt (F W) (1/4-β y*deriv (cgf X (μ W (β s))) (β s-β y)) y:=by
  have H:β s-β y∈interior (integrableExpSet X (μ W (β s))):=exp_domain W (β s) (show β s-β y∈Iio (β s) from sub_lt_self _ (β_pos y))
  have D:HasDerivAt (fun y↦β s-β y) (β y) y:=by simpa using (hasDerivAt_const y (β s)).fun_sub (β_D y)
  have E:HasDerivAt (cgf X (μ W (β s))) (deriv (cgf X (μ W (β s))) (β s-β y)) (β s-β y):=
    (analyticAt_cgf H).differentiableAt.hasDerivAt
  have G:=(((E.comp y D).neg).add ((hasDerivAt_id' y).div_const 4)).sub_const (log (4*π^2)/4)
  convert G using 1
  · funext z;exact F_cgf W s z
  · ring

theorem actual_F1(W:Weight)(s:ℝ):deriv (F W) s=F1 W s:=by
  rw [(cgf_first W s s).deriv,sub_self,cgf_mean W (β_pos s)]
  rfl

theorem actual_F2(W:Weight)(s:ℝ):iteratedDeriv 2 (F W) s=F2 W s:=by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have G:deriv (F W)=fun y↦1/4-β y*deriv (cgf X (μ W (β s))) (β s-β y):=funext (fun y↦(cgf_first W s y).deriv)
  rw [G]
  have D:HasDerivAt (fun y↦β s-β y) (β s) s:=by simpa using (hasDerivAt_const s (β s)).fun_sub (β_D s)
  have H:β s-β s∈interior (integrableExpSet X (μ W (β s))):=exp_domain W (β s) (show β s-β s∈Iio (β s) by simp [β_pos])
  have E:HasDerivAt (deriv (cgf X (μ W (β s)))) (deriv (deriv (cgf X (μ W (β s)))) (β s-β s)) (β s-β s):=
    (analyticAt_cgf H).deriv.differentiableAt.hasDerivAt
  have L:=((hasDerivAt_const s (1/4:ℝ)).fun_sub ((β_D s).mul (E.comp s D)))
  simp only [Pi.mul_apply,Function.comp_apply] at L
  rw [L.deriv,sub_self,cgf_mean W (β_pos s),←iteratedDeriv_one,←iteratedDeriv_succ',cgf_variance W (β_pos s)]
  unfold F2
  ring

theorem rhoPlus_exact(W:Weight)(s:ℝ):rhoPlus W s=8*(β s)^2*variance W (β s):=by
  unfold rhoPlus
  rw [actual_F1,actual_F2];unfold F1 F2;ring
theorem rhoPlus_strict(W:Weight)(s:ℝ):0<rhoPlus W s:=by
  rw [rhoPlus_exact]
  positivity [variance_strict W (β_pos s),β_pos s]
theorem ratioD_exact(W:Weight)(s:ℝ):
    ratioD W s=1-4*β s*mean W (β s)+4*(β s)^2*variance W (β s):=by
  unfold ratioD;rw [actual_F2];unfold F2;ring

#print axioms actual_F1
#print axioms actual_F2
#print axioms rhoPlus_strict
end AdS5CFT4.Localization.BoundaryMatter
