import AdS5CFT4.Perturbative.QSCOmegaAnalyticInteriorLipschitz
import AdS5CFT4.Perturbative.QSCOmegaModeLeastSquares

/-! Actual constant-mode removal target: the regular physical Cauchy
half-sum at W=0, evaluated against the original normalized dual Q.
Interior regularity, not unjustified endpoint continuity, yields
measurability of this residual. Endpoint values are immaterial to
the literal cut integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def omegaPhysicalTargetRaw(g:ℝ)(q qt:ℝ→Vec4)(t:ℝ):Vec4:=
  qt t-omegaPhysicalRegular g q qt 0 t*ᵥchiAction (q t)

def omegaPhysicalTarget(g:ℝ)(q qt:ℝ→Vec4):ℝ→Vec4:=
  (Ioo (-2*g) (2*g)).piecewise (omegaPhysicalTargetRaw g q qt) 0

theorem physical_target_raw_cont(g:ℝ)(q qt:ℝ→Vec4)
    (Q:∀i,ContinuousOn (fun t=>q t i) (Icc (-2*g) (2*g)))
    (J:∀i,ContinuousOn (fun t=>qt t i) (Icc (-2*g) (2*g)))
    (A:ContinuousOn (omegaPhysicalRegular g q qt 0) (Ioo (-2*g) (2*g)))(i:Fin 4):
    ContinuousOn (fun t=>omegaPhysicalTargetRaw g q qt t i) (Ioo (-2*g) (2*g)):=by
  have K(k:Fin 4):ContinuousOn (fun t=>chiAction (q t) k) (Ioo (-2*g) (2*g)):=by
    apply ContinuousOn.mono ?_ Ioo_subset_Icc_self
    fin_cases k
    · exact (Q 3).neg
    · exact Q 2
    · exact (Q 1).neg
    · exact Q 0
  have L(k:Fin 4):ContinuousOn (fun t=>omegaPhysicalRegular g q qt 0 t i k*
      chiAction (q t) k) (Ioo (-2*g) (2*g)):=
    ((continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn A)).mul (K k)
  unfold omegaPhysicalTargetRaw
  change ContinuousOn (fun t=>qt t i-∑k:Fin 4,omegaPhysicalRegular g q qt 0 t i k*
    chiAction (q t) k) (Ioo (-2*g) (2*g))
  simp only [Fin.sum_univ_four]
  exact ((J i).mono Ioo_subset_Icc_self).sub (((L 0).add (L 1)).add (L 2) |>.add (L 3))

theorem physical_target_good(g:ℝ)(q qt:ℝ→Vec4)
    (C:∀i,ContinuousOn (fun t=>omegaPhysicalTargetRaw g q qt t i) (Ioo (-2*g) (2*g))):
    (∀i,Measurable (fun t=>omegaPhysicalTarget g q qt t i))∧
      ∀i,ContinuousOn (fun t=>omegaPhysicalTarget g q qt t i) (Ioo (-2*g) (2*g)):=by
  constructor
  · intro i
    have M:Measurable ((Ioo (-2*g) (2*g)).piecewise
        (fun t=>omegaPhysicalTargetRaw g q qt t i) 0):=
      (C i).measurable_piecewise continuousOn_const measurableSet_Ioo
    convert M using 1
    funext t
    by_cases T:t∈Ioo (-2*g) (2*g)
    · simp only [omegaPhysicalTarget,Set.piecewise,T,ite_true,ite_false,Pi.zero_apply]
    · simp only [omegaPhysicalTarget,Set.piecewise,T,ite_true,ite_false,Pi.zero_apply]
  · intro i
    exact (C i).congr (fun t T=>by simp only [omegaPhysicalTarget,Set.piecewise,T,ite_true,ite_false,Pi.zero_apply])

theorem physical_trial_target_good(g d R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(T:NormalizedPhysicalTrial g d f):
    let q:=analyticCutQRaw g f T.mixed.Q false
    let qt:=analyticCutQRaw g f T.mixed.Q true
    (∀i,Measurable (fun t=>omegaPhysicalTarget g q qt t i))∧
      ∀i,ContinuousOn (fun t=>omegaPhysicalTarget g q qt t i) (Ioo (-2*g) (2*g)):=by
  apply physical_target_good
  apply physical_target_raw_cont
  · exact analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false
  · exact analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true
  · exact normalized_trial_omega_regular_cont g d R G R1 f F T 0

theorem omega_physical_regular_add_mode(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)(t:ℝ):
    omegaPhysicalRegular g q qt W t=W+omegaPhysicalRegular g q qt 0 t:=by
  unfold omegaPhysicalRegular omegaRegular omegaConstant
  abel

theorem physical_target_eq_iff(g:ℝ)(q qt:ℝ→Vec4)(W:Mat4)(t:ℝ)(V:t∈Ioo (-2*g) (2*g)):
    W*ᵥchiAction (q t)=omegaPhysicalTarget g q qt t↔
      omegaPhysicalRegular g q qt W t*ᵥchiAction (q t)=qt t:=by
  rw [omega_physical_regular_add_mode,add_mulVec]
  simp only [omegaPhysicalTarget,Set.piecewise,V,if_true,omegaPhysicalTargetRaw]
  exact eq_sub_iff_add_eq

#print axioms physical_trial_target_good
#print axioms physical_target_eq_iff
end AdS5CFT4.Perturbative.QSC.MixedQ
