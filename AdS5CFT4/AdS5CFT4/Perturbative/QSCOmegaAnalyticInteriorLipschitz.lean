import AdS5CFT4.Perturbative.QSCOmegaPVInteriorContinuous
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual analytic root wedge has local Lipschitz regularity
at every interior exponential cut point (while remaining only
half-Hölder at the endpoints), by the literal root chart away
from vanishing radicand and the original compact analytic circle. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set Filter Metric
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Matrix.Norms.Elementwise Topology NNReal
set_option backward.isDefEq.respectTransparency false

theorem normalizedRoot_contDiffAt(s:ℝ)(S:|s|<1):ContDiffAt ℝ 1 normalizedRoot s:=by
  have A:0<1-s^2:=by rw [←sq_abs];nlinarith [abs_nonneg s]
  have H:ContDiffAt ℝ 1 (fun t:ℝ=>Real.sqrt (1-t^2)) s:=
    ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt A.ne')
  have J:normalizedRoot=(fun t:ℝ=>(t:ℂ)+I*(Real.sqrt (1-t^2):ℂ)):=by
    funext t
    apply Complex.ext <;>simp [normalizedRoot,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [J]
  exact Complex.ofRealCLM.contDiff.contDiffAt.add
    ((contDiffAt_const (c:=I)).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp s H))

def expRoot(g y:ℝ):ℂ:=upperRoot g (Real.log y/(2*Real.pi))

theorem expRoot_interior_contDiff(g:ℝ)(G:0<g)(y:ℝ)(Y:y∈Ioo (Omega.cutLo g) (Omega.cutHi g)):
    ContDiffAt ℝ 1 (expRoot g) y:=by
  have P:0<y:=(Real.exp_pos _).trans Y.1
  have A:ContDiffAt ℝ 1 (cutNormalized g) y:=by
    unfold cutNormalized
    exact ((Real.contDiffAt_log.2 P.ne').div_const _).div_const _
  obtain ⟨V,_⟩:=exp_log_cut_inverse g y Y
  have B:|cutNormalized g y|<1:=edge_normalized_lt g _ G (abs_lt.mpr ⟨by linarith [V.1],V.2⟩)
  exact (normalizedRoot_contDiffAt _ B).comp y A

theorem analytic_wedge_interior_lipschitz(g R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)(q:ℂ→Mat4)
    (D:∀u,0<u.im→MatrixDiffAt q u):
    LocallyLipschitzOn (Ioo (Omega.cutLo g) (Omega.cutHi g))
      (omegaExpDensity (analyticCutQRaw g f q false) (analyticCutQRaw g f q true)):=by
  obtain ⟨K,L⟩:=compact_contDiff_lipschitz unitRootCircle (isCompact_sphere _ _)
    (analyticWedgeRoot g f q) (analytic_wedge_root g R G R1 f q F D)
  intro x X
  obtain ⟨B,t,T,H⟩:∃B:ℝ≥0,∃t∈𝓝 x,LipschitzOnWith B (expRoot g) t:=
    (expRoot_interior_contDiff g G x X).exists_lipschitzOnWith
  refine ⟨K*B,t∩Ioo (Omega.cutLo g) (Omega.cutHi g),
    inter_mem (mem_nhdsWithin_of_mem_nhds T) self_mem_nhdsWithin,
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y Y z Z
  have Q(y:ℝ)(Y:y∈Ioo (Omega.cutLo g) (Omega.cutHi g)):expRoot g y∈unitRootCircle:=by
    unfold expRoot
    exact by simp [unitRootCircle,mem_sphere_iff_norm,upperRoot_closed_norm g _ G
      (omega_exp_root_closed g G y (Ioo_subset_Icc_self Y))]
  rw [omega_exp_wedge_root g G f q y (Ioo_subset_Icc_self Y.2),
    omega_exp_wedge_root g G f q z (Ioo_subset_Icc_self Z.2)]
  have A:=L.dist_le_mul (expRoot g y) (Q y Y.2) (expRoot g z) (Q z Z.2)
  have E:=H.dist_le_mul y Y.1 z Z.1
  exact A.trans (by push_cast;rw [mul_assoc];exact mul_le_mul_of_nonneg_left E K.coe_nonneg)

theorem normalized_trial_omega_regular_cont(g d R:ℝ)(G:0<g)(R1:1<R)
    (f:Fin 4→ℂ→ℂ)(F:∀a w,‖w‖<R→AnalyticAt ℂ (f a) w)
    (T:NormalizedPhysicalTrial g d f)(W:Mat4):
    ContinuousOn (omegaPhysicalRegular g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true) W) (Ioo (-2*g) (2*g)):=by
  let q:=analyticCutQRaw g f T.mixed.Q false
  let qt:=analyticCutQRaw g f T.mixed.Q true
  have Q(i:Fin 4):ContinuousOn (fun t=>q t i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic false i
  have Q1(i:Fin 4):ContinuousOn (fun t=>qt t i) (Omega.rapiditySegment g):=
    analytic_cutQ_closed_cont g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic true i
  obtain ⟨M,M0,H⟩:=analytic_Qwedge_holder g R G R1 f T.mixed.Q F T.mixed.upperHolomorphic
  have A:=omega_regular_interior_cont (Omega.cutLo g) (Omega.cutHi g)
    (omegaExpDensity q qt) (omegaConstant g q qt W) (I/(2*Real.pi))
    (omega_exp_cont g G q qt Q Q1) (analytic_wedge_interior_lipschitz g R G R1 f F T.mixed.Q T.mixed.upperHolomorphic)
    M M0 H
  exact A.comp (by unfold Omega.expReal;fun_prop)
    (fun t V=>⟨Omega.expReal_strictMono V.1,Omega.expReal_strictMono V.2⟩)

#print axioms analytic_wedge_interior_lipschitz
#print axioms normalized_trial_omega_regular_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
