import AdS5CFT4.Perturbative.QSCResonantSixTuning

/-! At the physical intermediate dimension Δ=6 the
original Laurent source has a true codimension-one
selected resonance condition. Every analytic base
source of correct leading amplitudes admits exactly
one third-Laurent-coefficient shift along the v2
direction that allows the i=0 even seed to continue
to fourth order. All such source shifts remain
genuine analytic Laurent data of the same amplitude
normalization. No assertion for other columns or
the full nonlinear gluing zero follows. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix

def sixLaurentShift(g:ℝ)(f:Fin 4→ℂ→ℂ)(t:ℂ)(a:Fin 4)(x:ℂ):ℂ:=
  f a x+resonantLaurentDirection g 3 (t • resonanceW) a x

def sixPhysicalSeed(g:ℝ)(f:Fin 4→ℂ→ℂ)(k:ℕ):Type:=
  SixSeed (reducedLaurentP g f) (fun w=>chiAction (reducedLaurentP g f w)) k

theorem six_laurent_selected_unique(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA 6 a):
    ∃!t:ℂ,Nonempty (sixPhysicalSeed g (sixLaurentShift g f t) 4):=by
  let p:=reducedLaurentP g f
  let r:=fun w=>chiAction (p w)
  have P:=reducedLaurentP_even_analytic g G f F
  have R:=chiAction_even_analytic p P
  have A:p 0=resonanceA:=by
    funext a
    exact (reducedLaurentP_leading g f a).trans (L a)
  have B:r 0=chiAction resonanceA:=by change chiAction (p 0)=_;rw [A]
  obtain ⟨S⟩:=sixSeed_exists p r P R A B
  have E(t:ℂ):Nonempty (sixPhysicalSeed g (sixLaurentShift g f t) 4) ↔ t=I*sixObstruction S:=by
    let dp:=resonantReducedDirection g 3 (t • resonanceW)
    let dr:=fun w=>chiAction (dp w)
    have DP:EvenAnalytic dp:=resonant_direction_even g G 3 _
    have DR:EvenAnalytic dr:=chiAction_even_analytic _ DP
    have N:dp 0=t • resonanceW:=resonant_direction_zero g G 3 _
    have M:dr 0=chiAction (t • resonanceW):=by change chiAction (dp 0)=_;rw [N]
    unfold sixPhysicalSeed sixLaurentShift
    rw [resonant_actual_source_shift,chiAction_sourceShift]
    exact sixPerturb_tuning S P R A B t dp dr DP DR N M
  refine ⟨I*sixObstruction S,(E _).mpr rfl,fun t T=>(E t).mp T⟩

theorem six_laurent_shift_preserves(g:ℝ)(f:Fin 4→ℂ→ℂ)(t:ℂ)(R:ℝ)
    (F:∀a z,‖z‖<R→AnalyticAt ℂ (f a) z)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA 6 a):
    (∀a z,‖z‖<R→AnalyticAt ℂ (sixLaurentShift g f t a) z) ∧
    ∀a,(g:ℂ)^(kinMInt a)*sixLaurentShift g f t a 0=kinInputA 6 a:=by
  refine ⟨fun a z Z=>resonant_laurent_analytic g 3 (t • resonanceW) f R F a z Z,?_⟩
  intro a
  unfold sixLaurentShift
  rw [resonant_laurent_leading_unchanged g 3 (by decide),L]

theorem six_laurent_nontrivial_constraint(g:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(F:LaurentAnalytic f)
    (L:∀a,(g:ℂ)^(kinMInt a)*f a 0=kinInputA 6 a):
    ¬(Nonempty (sixPhysicalSeed g (sixLaurentShift g f 0) 4) ∧
      Nonempty (sixPhysicalSeed g (sixLaurentShift g f I) 4)):=by
  obtain ⟨t,_,U⟩:=six_laurent_selected_unique g G f F L
  rintro ⟨A,B⟩
  exact I_ne_zero ((U I B).trans (U 0 A).symm)

#print axioms six_laurent_selected_unique
#print axioms six_laurent_nontrivial_constraint
end AdS5CFT4.Perturbative.QSC.MixedQ
