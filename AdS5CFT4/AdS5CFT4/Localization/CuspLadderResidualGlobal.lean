import AdS5CFT4.Localization.CuspLadderResidualLocal
import AdS5CFT4.Localization.CuspLadderHarmonicBounds
/-! Actual quantitative fixed-ground stability at every finite
regular angle/coupling. The compact quotient control plus the
true coercive asymptotic potential imply an L² defect estimate
on the original whole-line Trial, not an assumed spectral gap. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderBirman
open Perturbative.CuspLadder

def diffV{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):ℝ:=
  T.v x-(T.f 0/S.trial.f 0)*S.trial.v x

lemma diff_jet{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):
    HasDerivAt (diff S T) (diffV S T x) x:=(T.jet x).sub ((S.trial.jet x).const_mul _)

lemma diff_meas{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial):Measurable (diff S T):=
  (continuous_iff_continuousAt.mpr (fun x=>(diff_jet S T x).continuousAt)).measurable

lemma sq_sub_L1{f g:ℝ→ℝ}(F:Measurable f)(G:Measurable g)(I:Integrable (fun x=>f x^2))(J:Integrable (fun x=>g x^2))(c:ℝ):
    Integrable (fun x=>(f x-c*g x)^2):=by
  apply ((I.const_mul 2).add (J.const_mul (2*c^2))).mono' (((F.sub (G.const_mul c)).pow_const 2).aestronglyMeasurable)
  exact ae_of_all _ (fun x=>by
    change ‖(f x-c*g x)^2‖≤2*f x^2+2*c^2*g x^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f x+c*g x)])

lemma diff_L1_sq{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial):
    Integrable (fun x=>diff S T x^2):=
  sq_sub_L1 (continuous_iff_continuousAt.mpr (fun x=>(T.jet x).continuousAt)).measurable
    (continuous_iff_continuousAt.mpr (fun x=>(S.trial.jet x).continuousAt)).measurable T.norm_L1 S.trial.norm_L1 _

lemma diffV_L1_sq{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial):
    Integrable (fun x=>diffV S T x^2):=by
  have F:Measurable T.v:=by rw [show T.v=deriv T.f from funext (fun x=>(T.jet x).deriv.symm)];exact measurable_deriv _
  have G:Measurable S.trial.v:=(continuous_iff_continuousAt.mpr (fun x=>(S.second x).continuousAt)).measurable
  exact sq_sub_L1 F G T.kinetic_L1 S.trial.kinetic_L1 _

def diffTrial{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(H:∃x,diff S T x≠0):Trial where
  f:=diff S T
  v:=diffV S T
  jet:=diff_jet S T
  norm_L1:=diff_L1_sq S T
  kinetic_L1:=diffV_L1_sq S T
  norm_pos:=by
    have C:Continuous (diff S T):=continuous_iff_continuousAt.mpr (fun x=>(diff_jet S T x).continuousAt)
    have X:(Function.support (diff S T)).Nonempty:=H
    have M:0<volume (Function.support (diff S T)):=(isOpen_ne_fun C continuous_const).measure_pos (μ:=volume) X
    apply (integral_pos_iff_support_of_nonneg (fun _=>sq_nonneg _) (diff_L1_sq S T)).mpr
    have W:Function.support (fun x=>diff S T x^2)=Function.support (diff S T):=by ext x;simp [Function.support]
    rwa [W]

lemma diff_ground_identity{κ φ a:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)
    (S:PositiveState κ φ a)(T:Trial)(H:∃x,diff S T x≠0):
    resMass S T=(∫x,diffV S T x^2)+a^2*(∫x,diff S T x^2)-κ*(∫x,shape φ x*diff S T x^2):=by
  let U:=diffTrial S T H
  have W(x:ℝ):U.v x+logSlope S x*U.f x=residual S T x:=by
    change diffV S T x+logSlope S x*diff S T x=_
    unfold diffV diff residual logSlope
    field_simp [(S.positive x).ne']
    ring
  have E:=actual_ground_form K P A S U
  simp_rw [W] at E
  change resMass S T=(rayleigh κ φ U+a^2)*trialNorm U at E
  have N:trialNorm U≠0:=U.norm_pos.ne'
  unfold rayleigh kinetic potential at E
  have J:( (∫x,U.v x^2)/trialNorm U-κ*((∫x,shape φ x*U.f x^2)/trialNorm U)+a^2)*trialNorm U=
      (∫x,U.v x^2)+a^2*trialNorm U-κ*(∫x,shape φ x*U.f x^2):=by field_simp [N] <;>ring
  rw [J] at E
  exact E

lemma far_cutoff{κ φ a:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a):
    ∃R:ℝ,0<R ∧ ∀x∉Icc (-R) R,κ*shape φ x≤a^2/2:=by
  let R:=1+Real.sqrt κ/a
  have S:0<Real.sqrt κ:=Real.sqrt_pos.mpr K
  have H:0<R:=by unfold R;positivity
  have B:κ≤a^2*R^2:=by
    have U:Real.sqrt κ≤a*R:=by unfold R;field_simp [A.ne'];nlinarith
    have J:=pow_le_pow_left₀ S.le U 2
    rwa [Real.sq_sqrt K.le,mul_pow] at J
  refine ⟨R,H,?_⟩
  intro x X
  have X1:R≤|x|:=by
    by_contra! N
    exact X (by rcases abs_lt.mp N with ⟨L,U⟩;exact ⟨L.le,U.le⟩)
  have J:=pow_le_pow_left₀ H.le X1 2
  rw [sq_abs] at J
  have M:=mul_le_mul_of_nonneg_left J (sq_nonneg a)
  have C:κ≤a^2*x^2:=B.trans M
  have V:0<Real.cosh x+Real.cos φ:=by linarith [Real.one_le_cosh x]
  unfold shape Perturbative.CuspLadder.kernel
  simp only [Prod.fst,Prod.snd,sub_zero,one_div,mul_one_div]
  apply (div_le_iff₀ (by positivity:0<8*(Real.cosh x+Real.cos φ))).mpr
  have D:Real.cosh x+Real.cos φ≥x^2/2:=by linarith [LadderHarmonic.cosh_half_lower x]
  have W:=mul_le_mul_of_nonneg_left D (sq_nonneg a)
  nlinarith only [C,W]

theorem fixed_ground_stability{κ φ a:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)(S:PositiveState κ φ a):
    ∃C:ℝ,0≤C ∧ ∀T:Trial,(∫x,diff S T x^2)≤C*resMass S T:=by
  obtain ⟨R,R0,V⟩:=far_cutoff K P A
  obtain ⟨B,B0,L⟩:=local_stability K P A R0 S
  let C:=2/a^2*(1+κ*peak φ*(2*R)*B)
  have C0:0≤C:=by unfold C;positivity [peak_pos P]
  refine ⟨C,C0,?_⟩
  intro T
  by_cases H:∃x,diff S T x≠0
  · let U:=diffTrial S T H
    have J:=diff_ground_identity K P A S T H
    have E:Integrable (fun x=>κ*(shape φ x*diff S T x^2)):=by
      change Integrable (fun x=>κ*(shape φ x*U.f x^2))
      exact (actual_potential_L1 P U).const_mul κ
    have I:=diff_L1_sq S T
    let s:=Icc (-R) R
    have SS:MeasurableSet s:=measurableSet_Icc
    have Z(x:ℝ):κ*(shape φ x*diff S T x^2)≤(a^2/2)*diff S T x^2+(κ*peak φ)*s.indicator (fun y=>diff S T y^2) x:=by
      by_cases X:x∈s
      · rw [indicator_of_mem X]
        have W:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shape_bound P x).2 K.le) (sq_nonneg (diff S T x))
        nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (diff S T x))]
      · rw [indicator_of_notMem X,mul_zero,add_zero]
        have W:=mul_le_mul_of_nonneg_right (V x X) (sq_nonneg (diff S T x))
        nlinarith
    have F:=integral_mono E ((I.const_mul (a^2/2)).add ((I.indicator SS).const_mul (κ*peak φ))) Z
    have E1:=integral_add (I.const_mul (a^2/2)) ((I.indicator SS).const_mul (κ*peak φ))
    simp only [Pi.add_apply] at E1 F
    rw [E1,integral_const_mul,integral_const_mul,integral_const_mul,integral_indicator SS] at F
    have W:(∫x in s,diff S T x^2)≤(2*R)*(B*resMass S T):=by
      haveI:IsFiniteMeasure (volume.restrict s):=Real.isFiniteMeasure_restrict_Icc _ _
      have E:=setIntegral_mono_on I.integrableOn (integrable_const (B*resMass S T)) measurableSet_Icc (fun x X=>L T x X)
      rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,←measureReal_def,compact_mass R0] at E
      exact E
    have I1:0≤∫x,diffV S T x^2:=integral_nonneg (fun _=>sq_nonneg _)
    have F1:=mul_le_mul_of_nonneg_left W (mul_nonneg K.le (peak_pos P).le)
    have E2:(a^2/2)*(∫x,diff S T x^2)≤(1+κ*peak φ*(2*R)*B)*resMass S T:=by nlinarith only [J,F,F1,I1]
    rw [show C*resMass S T=(2*(1+κ*peak φ*(2*R)*B)*resMass S T)/a^2 by unfold C;ring]
    apply (le_div_iff₀ (sq_pos_of_pos A)).mpr
    nlinarith only [E2]
  · push_neg at H
    simp_rw [H,zero_pow (by norm_num:2≠0),integral_zero]
    exact mul_nonneg C0 (integral_nonneg (fun _=>sq_nonneg _))

#print axioms diff_ground_identity
#print axioms fixed_ground_stability
end AdS5CFT4.Localization.LadderBirman
