import AdS5CFT4.Perturbative.QSCKonishiLaurentSource
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Original finite Laurent trial family for the
integer-spin Konishi optimization. Its free coefficients
are genuine arbitrary polynomial data; the fixed leading
products are obtained from the actual charges. For every
one of these trials, the previous theorem constructs
the actual analytic mixed Q on the physical upper domain.
No claim that every trial satisfies the nonlinear gluing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Polynomial
set_option backward.isDefEq.respectTransparency false

def trialLaurent(g d:ℝ)(c:Fin 4→Polynomial ℂ)(a:Fin 4)(w:ℂ):ℂ:=
  (g:ℂ)^(-kinMInt a)*kinInputA d a+w*(c a).eval w

theorem trialLaurent_differentiable(g d:ℝ)(c:Fin 4→Polynomial ℂ)(a:Fin 4):
    Differentiable ℂ (trialLaurent g d c a):=by
  unfold trialLaurent
  exact (differentiable_const _).add (differentiable_id.mul (c a).differentiable)

theorem trialLaurent_analytic(g d:ℝ)(c:Fin 4→Polynomial ℂ)(a:Fin 4)(w:ℂ):
    AnalyticAt ℂ (trialLaurent g d c a) w:=(trialLaurent_differentiable g d c a).analyticAt w

theorem trialLaurent_leading(g d:ℝ)(G:0<g)(c:Fin 4→Polynomial ℂ)(a:Fin 4):
    (g:ℂ)^(kinMInt a)*trialLaurent g d c a 0=kinInputA d a:=by
  unfold trialLaurent
  rw [zero_mul,add_zero,←mul_assoc,←zpow_add₀ (Complex.ofReal_ne_zero.mpr G.ne'),add_neg_cancel,zpow_zero,one_mul]

structure PhysicalTrial(g d:ℝ)(c:Fin 4→Polynomial ℂ) where
  data:KonishiUpperData d
  actualP:data.P=laurentP g (trialLaurent g d c)
  actualR:data.R=(fun w=>chiAction (laurentP g (trialLaurent g d c) w))
  mixed:KonishiMixedSolution data

theorem polynomial_trial_exists(g d:ℝ)(G:0<g)(D:4<d)(E:d<5)(c:Fin 4→Polynomial ℂ):
    Nonempty (PhysicalTrial g d c):=by
  obtain ⟨X,P,R,⟨Q⟩⟩:=laurent_physical_mixed g d G D E (trialLaurent g d c)
    (fun a w _=>trialLaurent_analytic g d c a w) (trialLaurent_leading g d G c)
  exact ⟨⟨X,P,R,Q⟩⟩

#print axioms trialLaurent_leading
#print axioms polynomial_trial_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
