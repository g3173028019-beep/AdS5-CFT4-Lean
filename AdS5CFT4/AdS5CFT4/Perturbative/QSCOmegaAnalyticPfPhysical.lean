import AdS5CFT4.Perturbative.QSCOmegaAnalyticWedgeHolder
import AdS5CFT4.Perturbative.QSCKonishiAdaptiveGlobal

/-! Complete short-cut Pf reduction for the previously constructed
actual analytic Konishi mixed trial, including integer-tuned trials.
Its genuine charge leading determinant and chi pairing remove two
separate hypotheses; its analytic root profiles supply Hölder and
actual PV automatically. Only nonlinear physical Qω gluing plus
constant-zero-mode normalization remain, not an extra off-cut Pf. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set Filter Metric
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Matrix.Norms.Elementwise Topology NNReal
set_option backward.isDefEq.respectTransparency false

theorem analytic_cutQ_closed_cont(g R:ℝ)(G:0<g)(R1:1<R)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)
    (F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(D:∀u,0<u.im→MatrixDiffAt q u)
    (b:Bool)(i:Fin 4):
    ContinuousOn (fun t=>analyticCutQRaw g f q b t i) (Omega.rapiditySegment g):=by
  have rootMem (t : ℝ) (T : t ∈ Omega.rapiditySegment g) : upperRoot g t∈unitRootCircle:=by
    have H:|t|≤2*g:=abs_le.mpr ⟨by linarith [T.1],T.2⟩
    simp [unitRootCircle,mem_sphere_iff_norm,upperRoot_closed_norm g t G H]
  have A:ContinuousOn (fun x=>analyticRootQRaw g f q x i) unitRootCircle:=
    fun x X=>(analytic_raw_rootQ_analytic g R f q F D x (unitCircle_domain g R G R1 X) i).continuousAt.continuousWithinAt
  have B:ContinuousOn (fun x:ℂ=>analyticRootQRaw g f q x⁻¹ i) unitRootCircle:=
    fun x X=>(analytic_inverse_rootQ g R G R1 f q F D x X i).continuousAt.continuousWithinAt
  have E (t : ℝ) (T : t ∈ Omega.rapiditySegment g) :
      analyticRootQRaw g f q (if b then (upperRoot g t)⁻¹ else upperRoot g t) i=
        analyticCutQRaw g f q b t i:=by
    rw [analytic_rootQ_closed_bank g G f q t (abs_le.mpr ⟨by linarith [T.1],T.2⟩) b]
  cases b
  · have H:=A.comp (upperRoot_continuous_all g).continuousOn rootMem
    exact H.congr (fun t T=>(E t T).symm)
  · have H:=B.comp (upperRoot_continuous_all g).continuousOn rootMem
    exact H.congr (fun t T=>(E t T).symm)

def analyticCutDual(g:ℝ)(f:Fin 4→ℂ→ℂ)(q:ℂ→Mat4)(v:ℝ):Vec4:=
  upQ (analyticBankP g f false v) (q ((v:ℂ)+I/2))

theorem analytic_trial_omega_Pf(g d R:ℝ)(G:0<g)(D:4<d)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (T:AnalyticPhysicalTrial g d f)(W:Mat4)(S:Wᵀ= -W)
    (J:∀v∈Ioo (-2*g) (2*g),
      omegaPhysicalRegular g (analyticCutQRaw g f T.mixed.Q false)
        (analyticCutQRaw g f T.mixed.Q true) W v*ᵥanalyticCutDual g f T.mixed.Q v=
          analyticCutQRaw g f T.mixed.Q true v)
    (u:ℂ)(U:Omega.OffCut g (Omega.expCoord u)):
    omegaPf (Omega.actualOmega g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true) W u)=
        omegaPf (omegaConstant g (analyticCutQRaw g f T.mixed.Q false)
          (analyticCutQRaw g f T.mixed.Q true) W):=by
  let p:=analyticBankP g f false
  let r:=fun v:ℝ=>chiAction (p v)
  let C:=fun v:ℝ=>T.mixed.Q ((v:ℂ)+I/2)
  let qt:=analyticCutQRaw g f T.mixed.Q true
  have E:Omega.cutQ r C=analyticCutQRaw g f T.mixed.Q false:=rfl
  obtain ⟨M,M0,H⟩:=analytic_Qwedge_holder g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic
  rw [←E]
  apply physical_Qomega_Pf_holder g G p r qt C W
    (fun i=>by rw [E];exact analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i)
    (analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true)
    S M M0 (by rw [E];exact H)
  · intro v _
    exact mixed_noninteger_det_nonzero T.mixed D _ (by norm_num [Complex.add_im,Complex.div_im,C])
  · exact fun v _=>chiAction_null (p v)
  · simpa only [E,qt,p,C,analyticCutDual] using J
  · exact U

theorem analytic_trial_omega_actual_mean(g d R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (T:AnalyticPhysicalTrial g d f)(W:Mat4)(v:ℝ)(V:v∈Ioo (-2*g) (2*g))(i j:Fin 4):
    Tendsto (fun e:ℝ=>(Omega.actualOmega g (analyticCutQRaw g f T.mixed.Q false)
        (analyticCutQRaw g f T.mixed.Q true) W (Omega.lowerBank v e) i j+
      Omega.actualOmega g (analyticCutQRaw g f T.mixed.Q false)
        (analyticCutQRaw g f T.mixed.Q true) W (Omega.upperBank v e) i j)/2)
      (𝓝[>] 0) (𝓝 (omegaPhysicalRegular g (analyticCutQRaw g f T.mixed.Q false)
        (analyticCutQRaw g f T.mixed.Q true) W v i j)):=by
  obtain ⟨M,M0,H⟩:=analytic_Qwedge_holder g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic
  exact omega_physical_holder_regular_limit g G _ _ W v
    (analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false)
    (analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true) V M M0 H i j

#print axioms analytic_trial_omega_Pf
#print axioms analytic_trial_omega_actual_mean
end AdS5CFT4.Perturbative.QSC.MixedQ
