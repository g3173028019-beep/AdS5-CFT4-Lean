import AdS5CFT4.Perturbative.QSCOmegaPhysicalEndpoints

/-! Closed-cut extension of the literal physical gluing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem physical_first_gluing_closed(g d R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (T:NormalizedPhysicalTrial g d f)(W:Mat4)(H:physicalFirstGluing g d f T W):
    ∀t∈Icc (-2*g) (2*g),omegaPhysicalRegular g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true) W t*ᵥanalyticBankDual g f T.mixed.Q false t=
        analyticCutQRaw g f T.mixed.Q true t:=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  have Q(i:Fin 4):ContinuousOn (fun t=>q t i) (Icc (-2*g) (2*g)):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i
  have J(i:Fin 4):ContinuousOn (fun t=>qt t i) (Icc (-2*g) (2*g)):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true i
  have K:=normalized_trial_omega_closed_cont g d R G R1 f F T W
  have L(k:Fin 4):ContinuousOn (fun t=>chiAction (q t) k) (Icc (-2*g) (2*g)):=by
    fin_cases k
    · exact (Q 3).neg
    · exact Q 2
    · exact (Q 1).neg
    · exact Q 0
  have A(i k:Fin 4):ContinuousOn (fun t=>omegaPhysicalRegular g q qt W t i k*
      chiAction (q t) k) (Icc (-2*g) (2*g)):=
    ((continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn K)).mul (L k)
  have D(i:Fin 4):ContinuousOn (fun t=>(omegaPhysicalRegular g q qt W t*ᵥchiAction (q t)) i) (Icc (-2*g) (2*g)):=by
    change ContinuousOn (fun t=>∑k:Fin 4,omegaPhysicalRegular g q qt W t i k*
      chiAction (q t) k) _
    simp only [Fin.sum_univ_four]
    exact (((A i 0).add (A i 1)).add (A i 2)).add (A i 3)
  intro t V
  rw [normalized_trial_bank_raising g d f T false t]
  funext i
  have E:EqOn (fun t=>(omegaPhysicalRegular g q qt W t*ᵥchiAction (q t)) i) (fun t=>qt t i) (Ioo (-2*g) (2*g)):=by
    intro v Pv
    have E:=H v Pv
    rw [normalized_trial_bank_raising g d f T false v] at E
    exact congrFun E i
  have Z:Icc (-2*g) (2*g)⊆closure (Ioo (-2*g) (2*g)):=by rw [closure_Ioo (by linarith : -2*g≠2*g)]
  exact E.of_subset_closure (D i) (J i) Ioo_subset_Icc_self Z V

#print axioms physical_first_gluing_closed
end AdS5CFT4.Perturbative.QSC.MixedQ
