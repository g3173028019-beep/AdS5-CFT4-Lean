import AdS5CFT4.Perturbative.QSCResonantSixAllSeeds
import AdS5CFT4.Perturbative.QSCAdaptiveFromActualSeed
import AdS5CFT4.Perturbative.QSCAdaptivePhysicalCut

/-! The simultaneous Δ=6 resonance can truly be
passed by that one selected actual Laurent
coefficient tuning. Every genuine matrix seed to
the necessary order is constructed, and the
adaptive actual upper transfer produces the full
mixed solution. No nonlinear physical gluing zero
or unique resonant gauge is inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex

def literalUpperData(g d:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f)
    (A:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA d a)(H:ℝ)
    (J:∀z,Above H z→laurentP g f z=physicalPChart (reducedLaurentP g f) z):
    KonishiUpperData d where
  reducedP:=reducedLaurentP g f
  reducedR:=fun w=>chiAction (reducedLaurentP g f w)
  evenP:=reducedLaurentP_even_analytic _ G _ F
  evenR:=chiAction_even_analytic _ (reducedLaurentP_even_analytic _ G _ F)
  reducedNull:=fun _=>chiAction_null _
  leadingProducts:=by
    have B:reducedLaurentP g f 0=kinInputA d:=by
      funext a
      exact (reducedLaurentP_leading _ _ _).trans (A a)
    intro a
    rw [B]
    exact kinInputA_products _ _
  P:=laurentP g f
  R:=fun z=>chiAction (laurentP g f z)
  analyticP:=laurentP_upper_diff _ G _ F
  analyticR:=chiAction_upper_diff _ (laurentP_upper_diff _ G _ F)
  nullUpper:=fun _ _=>chiAction_null _
  asymHeight:=H
  asymP:=J
  asymR:=by
    intro z Z
    rw [J z Z]
    exact chiAction_physical_chart _ _

theorem six_compatible_global(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA 6 a)
    (S:sixPhysicalSeed g f 4):Nonempty (AnalyticPhysicalTrial g 6 f):=by
  obtain ⟨H,J⟩:=laurentP_eventual_chart g G f
  let X:=literalUpperData g 6 G f F L H J
  have A:reducedLaurentP g f 0=resonanceA:=by
    funext a
    exact (reducedLaurentP_leading _ _ _).trans (L a)
  obtain ⟨T⟩:=six_matrix_seed (reducedLaurentP g f) X.evenP A S 12
  have K:ChargeCap 6 4:=by constructor <;>norm_num
  obtain ⟨M⟩:=adaptive_mixed_from_seed 6 (by norm_num) 4 K X T
  exact ⟨⟨X,rfl,rfl,M.solution⟩⟩

theorem six_laurent_tuned_global(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(R:ℝ)(R1:1<R)
    (F:∀a z,‖z‖<R→AnalyticAt ℂ (f a) z)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA 6 a):
    ∃t:ℂ,Nonempty (AnalyticPhysicalTrial g 6 (sixLaurentShift g f t)) ∧
      (∀a z,‖z‖<R→AnalyticAt ℂ (sixLaurentShift g f t a) z) ∧
      ∀a,(g:ℂ)^(kinMInt a)*sixLaurentShift g f t a 0=kinInputA 6 a:=by
  obtain ⟨t,⟨S⟩,_⟩:=six_laurent_selected_unique g G f (fun a w W=>F a w (W.trans R1)) L
  have ⟨A,B⟩:=six_laurent_shift_preserves g f t R F L
  exact ⟨t,six_compatible_global g G (sixLaurentShift g f t) (fun a w W=>A a w (W.trans R1)) B S,A,B⟩

#print axioms six_compatible_global
#print axioms six_laurent_tuned_global
end AdS5CFT4.Perturbative.QSC.MixedQ
