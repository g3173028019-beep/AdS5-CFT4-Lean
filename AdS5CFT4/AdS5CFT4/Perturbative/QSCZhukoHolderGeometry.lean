import AdS5CFT4.Perturbative.QSCOmegaHolderPhysical
import AdS5CFT4.Perturbative.QSCAnalyticSameBank
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual square-root modulus at the two Zhukovsky branch endpoints.
No global Lipschitz property of the physical cut root has been assumed.
The positive exponential coordinate's logarithm is Lipschitz on its
actual compact interval, so the same exponent survives the change of
variables used in the ω spectral integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set Filter Metric
open AdS5CFT4.Perturbative.QSC.ShortCut
open AdS5CFT4.Perturbative.QSC.Curvature (rapidity)
open scoped Matrix.Norms.Elementwise Topology NNReal
set_option backward.isDefEq.respectTransparency false

theorem upperRoot_closed_norm(g t:ℝ)(G:0<g)(T:|t|≤2*g):‖upperRoot g t‖=1:=by
  have A:|t/(2*g)|≤1:=by
    rw [abs_div,abs_of_pos (by positivity:0<2*g)]
    exact (div_le_one (by positivity)).mpr T
  have B:(t/(2*g))^2≤1:=by
    rw [←sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) A 2
  have E:Complex.normSq (upperRoot g t)=1:=by
    rw [Complex.normSq_apply]
    change (t/(2*g))*(t/(2*g))+(√(1-(t/(2*g))^2))*(√(1-(t/(2*g))^2))=1
    rw [Real.mul_self_sqrt (sub_nonneg.mpr B)]
    ring
  rw [Complex.normSq_eq_norm_sq] at E
  nlinarith [norm_nonneg (upperRoot g t)]

theorem upperRoot_closed_map(g t:ℝ)(G:0<g)(T:|t|≤2*g):rapidity g (upperRoot g t)=(t:ℂ):=by
  unfold rapidity
  rw [Complex.inv_eq_conj (upperRoot_closed_norm g t G T)]
  apply Complex.ext
  · simp [Complex.mul_re,Complex.add_re,upperRoot]
    field_simp [G.ne']
    ring
  · simp [Complex.mul_im,Complex.add_im,upperRoot]

theorem sqrt_abs_diff_le(a b:ℝ)(A:0≤a)(B:0≤b):
    |Real.sqrt a-Real.sqrt b|≤Real.sqrt |a-b|:=by
  apply Real.abs_le_sqrt
  by_cases H:b≤a
  · rw [abs_of_nonneg (sub_nonneg.mpr H)]
    have X:=Real.sqrt_le_sqrt H
    have Y:=mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr X)
    nlinarith [Real.sq_sqrt A,Real.sq_sqrt B]
  · have H':a≤b:=le_of_lt (lt_of_not_ge H)
    rw [abs_of_nonpos (sub_nonpos.mpr H')]
    have X:=Real.sqrt_le_sqrt H'
    have Y:=mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr X)
    nlinarith [Real.sq_sqrt A,Real.sq_sqrt B]

def normalizedRoot(t:ℝ):ℂ:=⟨t,Real.sqrt (1-t^2)⟩

theorem normalizedRoot_holder(a b:ℝ)(A:|a|≤1)(B:|b|≤1):
    ‖normalizedRoot a-normalizedRoot b‖≤2*Real.sqrt (2*|a-b|):=by
  have A0:0≤1-a^2:=by rw [←sq_abs];nlinarith [abs_nonneg a]
  have B0:0≤1-b^2:=by rw [←sq_abs];nlinarith [abs_nonneg b]
  have K:|a-b|≤2:=by
    calc
      _≤|a|+|b|:=abs_sub a b
      _≤2:=by linarith
  have J:|a-b|≤Real.sqrt (2*|a-b|):=
    Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg (a-b),mul_nonneg (abs_nonneg (a-b)) (sub_nonneg.mpr K)])
  have E:|(1-a^2)-(1-b^2)|≤2*|a-b|:=by
    rw [show (1-a^2)-(1-b^2)=-(a+b)*(a-b) by ring,abs_mul,abs_neg]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_add_le a b).trans (by linarith)
  have L:|Real.sqrt (1-a^2)-Real.sqrt (1-b^2)|≤Real.sqrt (2*|a-b|):=
    (sqrt_abs_diff_le _ _ A0 B0).trans (Real.sqrt_le_sqrt E)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |a-b|+|Real.sqrt (1-a^2)-Real.sqrt (1-b^2)|≤_
  linarith

theorem compact_contDiff_lipschitz {E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    [NormedAddCommGroup F][NormedSpace ℂ F][CompleteSpace F]
    (s:Set E)(S:IsCompact s)(f:E→F)(A:∀x∈s,AnalyticAt ℂ f x):
    ∃K:ℝ≥0,LipschitzOnWith K f s:=by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact S
  intro x X
  obtain ⟨K,t,T,L⟩:∃K:ℝ≥0,∃t∈𝓝 x,LipschitzOnWith K f t:=
    ((A x X).contDiffAt (n:=1)).exists_lipschitzOnWith
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds T,L⟩

def cutNormalized(g y:ℝ):ℝ:=(Real.log y/(2*Real.pi))/(2*g)

theorem cutNormalized_lipschitz(g:ℝ)(G:0<g):
    ∃K:ℝ≥0,LipschitzOnWith K (cutNormalized g) (Omega.cutSegment g):=by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
  intro x X
  have H:0<x:=(Real.exp_pos _).trans_le X.1
  have A:ContDiffAt ℝ 1 (cutNormalized g) x:=by
    unfold cutNormalized
    exact ((Real.contDiffAt_log.2 H.ne').div_const _).div_const _
  obtain ⟨K,t,T,L⟩:=A.exists_lipschitzOnWith
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds T,L⟩

theorem cutNormalized_le(g:ℝ)(G:0<g)(y:ℝ)(Y:y∈Omega.cutSegment g):
    |cutNormalized g y|≤1:=by
  rw [←Omega.expReal_image g G] at Y
  obtain ⟨v,V,E⟩:=Y
  rw [←E]
  unfold cutNormalized
  rw [Omega.logExpReal,abs_div,abs_of_pos (by positivity:0<2*g)]
  exact (div_le_one (by positivity)).mpr (abs_le.mpr ⟨by linarith [V.1],V.2⟩)

theorem omega_exp_root_holder(g:ℝ)(G:0<g):
    ∃M:ℝ,0≤M∧∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖upperRoot g (Real.log y/(2*Real.pi))-upperRoot g (Real.log x/(2*Real.pi))‖≤
        M*Real.sqrt |y-x|:=by
  obtain ⟨K,L⟩:=cutNormalized_lipschitz g G
  refine ⟨2*Real.sqrt (2*K),by positivity,?_⟩
  intro x X y Y
  have D:|cutNormalized g y-cutNormalized g x|≤K*|y-x|:=by
    simpa only [Real.dist_eq] using L.dist_le_mul y Y x X
  change ‖normalizedRoot (cutNormalized g y)-normalizedRoot (cutNormalized g x)‖≤_
  calc
    _≤2*Real.sqrt (2*|cutNormalized g y-cutNormalized g x|):=
      normalizedRoot_holder _ _ (cutNormalized_le g G y Y) (cutNormalized_le g G x X)
    _≤2*Real.sqrt (2*((K:ℝ)*|y-x|)):=by gcongr
    _=2*Real.sqrt (2*K)*Real.sqrt |y-x|:=by
      rw [show 2*((K:ℝ)*|y-x|)= (2*K)*|y-x| by ring,Real.sqrt_mul (by positivity:0≤2*(K:ℝ))]
      ring

#print axioms omega_exp_root_holder
end AdS5CFT4.Perturbative.QSC.MixedQ
