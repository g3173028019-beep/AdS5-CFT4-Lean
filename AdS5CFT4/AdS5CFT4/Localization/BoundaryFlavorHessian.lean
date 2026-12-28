import AdS5CFT4.Localization.BoundaryFlavorSource
/-! Actual whole-hemisphere coupling Hessian at fixed q, before
taking the synchronized many-flavour limit. Only the physical
identification with the displacement Ward observable is external. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
open BoundaryNeumann
def β(s:ℝ):ℝ:=8*π^2*exp (-s)
def color(N:ℕ):ℝ:=(N:ℝ)^2/4
def F(N q:ℕ)(s:ℝ):ℝ:= -log (part N q (β s))-color N*log (β s)
def mean(N q:ℕ)(b:ℝ):ℝ:=(∫x,halfsq x ∂μ N q b)/(μ N q b).real univ
def variance(N q:ℕ)(b:ℝ):ℝ:=(∫x,(halfsq x)^2 ∂μ N q b)/(μ N q b).real univ-(mean N q b)^2
theorem β_pos(s:ℝ):0<β s:=by unfold β;positivity
theorem β_D(s:ℝ):HasDerivAt β (-β s) s:=by
  unfold β
  convert (((hasDerivAt_id' s).neg.exp).const_mul (8*π^2)) using 1
  simp only [Pi.neg_apply,id_eq] <;>ring
theorem β_log(s:ℝ):log (β s)=log (8*π^2)-s:=by
  unfold β
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp]
  ring
theorem F_cgf(N q:ℕ)(s y:ℝ):
    F N q y= -cgf halfsq (μ N q (β s)) (β s-β y)+color N*y-color N*log (8*π^2):=by
  unfold F cgf
  rw [measured_mgf N q (β_pos s) (sub_lt_self _ (β_pos y)),sub_sub_cancel,β_log]
  ring
theorem cgf_mean(N:ℕ){q:ℕ}(Q:0<q){b:ℝ}(B:0<b):
    deriv (cgf halfsq (μ N q b)) 0=mean N q b:=
  deriv_cgf_zero (exp_domain N Q B (show (0:ℝ)∈Iio b from B))
theorem cgf_variance(N:ℕ){q:ℕ}(Q:0<q){b:ℝ}(B:0<b):
    iteratedDeriv 2 (cgf halfsq (μ N q b)) 0=variance N q b:=by
  simpa [variance,cgf_mean N Q B,mgf_zero'] using iteratedDeriv_two_cgf (exp_domain N Q B (show (0:ℝ)∈Iio b from B))
theorem actual_first(N:ℕ){q:ℕ}(Q:0<q)(s y:ℝ):
    HasDerivAt (F N q) (color N-β y*deriv (cgf halfsq (μ N q (β s))) (β s-β y)) y:=by
  have H:β s-β y∈interior (integrableExpSet halfsq (μ N q (β s))):=
    exp_domain N Q (β_pos s) (show β s-β y ∈ Iio (β s) from sub_lt_self _ (β_pos y))
  have D:HasDerivAt (fun y↦β s-β y) (β y) y:=by
    simpa using (hasDerivAt_const y (β s)).fun_sub (β_D y)
  have E:HasDerivAt (cgf halfsq (μ N q (β s))) (deriv (cgf halfsq (μ N q (β s))) (β s-β y)) (β s-β y):=
    (analyticAt_cgf H).differentiableAt.hasDerivAt
  have G:=(((E.comp y D).neg).add ((hasDerivAt_id' y).const_mul (color N))).sub_const (color N*log (8*π^2))
  convert G using 1
  · funext z;exact F_cgf N q s z
  · ring
theorem actual_F1(N:ℕ){q:ℕ}(Q:0<q)(s:ℝ):
    deriv (F N q) s=color N-β s*mean N q (β s):=by
  rw [(actual_first N Q s s).deriv,sub_self,cgf_mean N Q (β_pos s)]
theorem actual_F2(N:ℕ){q:ℕ}(Q:0<q)(s:ℝ):
    iteratedDeriv 2 (F N q) s=β s*mean N q (β s)-(β s)^2*variance N q (β s):=by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have G:deriv (F N q)=fun y↦color N-β y*deriv (cgf halfsq (μ N q (β s))) (β s-β y):=
    funext (fun y↦(actual_first N Q s y).deriv)
  rw [G]
  have D:HasDerivAt (fun y↦β s-β y) (β s) s:=by
    simpa using (hasDerivAt_const s (β s)).fun_sub (β_D s)
  have H:β s-β s∈interior (integrableExpSet halfsq (μ N q (β s))):=
    exp_domain N Q (β_pos s) (show β s-β s∈Iio (β s) by simp [β_pos])
  have E:HasDerivAt (deriv (cgf halfsq (μ N q (β s)))) (deriv (deriv (cgf halfsq (μ N q (β s)))) (β s-β s)) (β s-β s):=
    (analyticAt_cgf H).deriv.differentiableAt.hasDerivAt
  have L:=((hasDerivAt_const s (color N)).fun_sub ((β_D s).mul (E.comp s D)))
  simp only [Pi.mul_apply,Function.comp_apply] at L
  rw [L.deriv,sub_self,cgf_mean N Q (β_pos s),←iteratedDeriv_one,←iteratedDeriv_succ',cgf_variance N Q (β_pos s)]
  ring
#print axioms actual_F1
#print axioms actual_F2
end AdS5CFT4.Localization.BoundaryFlavor
