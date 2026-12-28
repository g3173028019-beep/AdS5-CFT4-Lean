import AdS5CFT4.Perturbative.QSCCurvatureAngularMoments
import AdS5CFT4.Perturbative.QSCCurvatureGammaKernel
import Mathlib.Analysis.Normed.Group.Bounded

/-! Analytic definition of the selected J=2 small-spin curvature
from the supplied NLO QSC contour formula Eq.(4.46), after actual
Jacobian regularization and true normalized Fourier cancellation.
This is a finite-g observable under that input, not a solution
of the entire nonlinear integer-spin QSC. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Real Complex Set MeasureTheory Filter BES
open scoped Topology

theorem h_joint_continuous:Continuous (fun p:ℝ×ℝ=>h p.1 p.2):=by
  apply continuous_iff_continuousAt.mpr
  intro p
  let R:=|p.1|+1
  have P: -R<p.1 ∧ p.1<R:=by
    dsimp [R]
    constructor <;> linarith [le_abs_self p.1,neg_abs_le p.1]
  exact (h_continuousOn R (by dsimp [R];positivity) p ⟨⟨P.1.le,P.2.le⟩,mem_univ _⟩).continuousAt
    (prod_mem_nhds (Icc_mem_nhds P.1 P.2) univ_mem)

theorem angleSum_continuous(ms:List Term){f:ℝ→ℂ}(C:Continuous f):Continuous (angleSum ms f):=by
  induction ms with
  | nil=>exact continuous_const
  | cons m ms IH=>
    have C1:Continuous (fun θ=>f θ^m.ak*mode m.k θ):=
      (C.pow m.ak).mul (show Continuous (mode m.k) by unfold mode;fun_prop)
    have C2:Continuous (fun θ=>f θ^m.bk*mode m.l θ):=
      (C.pow m.bk).mul (show Continuous (mode m.l) by unfold mode;fun_prop)
    have H:Continuous (m.angle f):=by
      unfold Term.angle
      exact continuous_const.mul ((C1.comp continuous_fst).mul (C2.comp continuous_snd))
    exact H.add IH

theorem weight_fixed_continuous(c:ℝ):Continuous (angularWeight c):=by
  have E:angularWeight c=angleSum (allTerms (tRatio c) (sRatio c)) (h c):=by
    funext p
    have N(θ:ℝ):circle θ≠0:=Complex.exp_ne_zero _
    unfold angularWeight
    rw [actual_all_terms _ _ _ _ (circle p.1) (circle p.2) (N _) (N _),angle_equiv]
  rw [E]
  exact angleSum_continuous _ (h_fixed_continuous c)

theorem chord_continuous:Continuous chord:=by unfold chord;fun_prop

theorem pair_L1{f:ℝ×ℝ→ℂ}(C:Continuous f):Integrable f anglePair:=by
  rw [show (anglePair:Measure (ℝ×ℝ))=(volume.prod volume).restrict (Ioc 0 (2*π) ×ˢ Ioc 0 (2*π)) by exact Measure.prod_restrict _ _]
  apply (C.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

-- The Euler constant eul is kept arbitrary: its full contribution
-- to the actual regularized integral is exactly zero.
def fullCurvature(g eul:ℝ):ℂ:=1/2*avg2
  (fun p=>angularWeight (2*π*g) p*((regGamma (g*chord p)-eul:ℝ):ℂ))
def curvature(g:ℝ):ℂ:=1/2*avg2
  (fun p=>angularWeight (2*π*g) p*(regGamma (g*chord p):ℂ))

theorem full_L1(g eul:ℝ):Integrable
    (fun p=>angularWeight (2*π*g) p*((regGamma (g*chord p)-eul:ℝ):ℂ)) anglePair:=by
  apply pair_L1
  have W:=weight_fixed_continuous (2*π*g)
  have R:Continuous (fun p:ℝ×ℝ=>regGamma (g*chord p)-eul):=
    (gamma_continuous.comp (continuous_const.mul chord_continuous)).sub continuous_const
  exact W.mul (Complex.continuous_ofReal.comp R)

theorem actual_euler_cancellation(g eul:ℝ):fullCurvature g eul=curvature g:=by
  have W:Integrable (angularWeight (2*π*g)) anglePair:=pair_L1 (weight_fixed_continuous _)
  have A:Integrable (fun p=>angularWeight (2*π*g) p*(regGamma (g*chord p):ℂ)) anglePair:=by
    simpa using full_L1 g 0
  have E:(fun p=>angularWeight (2*π*g) p*((regGamma (g*chord p)-eul:ℝ):ℂ))=
    fun p=>angularWeight (2*π*g) p*(regGamma (g*chord p):ℂ)-(eul:ℂ)*angularWeight (2*π*g) p:=by
    funext p
    rw [Complex.ofReal_sub]
    ring
  unfold fullCurvature curvature
  rw [E]
  unfold avg2
  rw [integral_sub A (W.const_mul _),integral_const_mul,mul_sub]
  have Z:=actual_zero_mode (2*π*g)
  unfold avg2 at Z
  have N:(1/(2*(π:ℂ)))^2≠0:=by
    have P:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
    exact pow_ne_zero _ (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) P))
  have I:∫ p,angularWeight (2*π*g) p ∂anglePair=0:=(mul_eq_zero.mp Z).resolve_left N
  simp [I]

#print axioms weight_fixed_continuous
#print axioms full_L1
#print axioms actual_euler_cancellation
end AdS5CFT4.Perturbative.QSC.Curvature
