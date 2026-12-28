import AdS5CFT4.Localization.CuspLadderBirmanGroundLine
/-! Local quantitative control of a trial by the actual positive
ground state. True measured Cauchy–Schwarz on a compact interval
and quotient FTC, without assuming a spectral gap or smooth
dependence of the interacting eigenstate. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Localization.LadderBirman
open Perturbative.CuspLadder

def diff{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial)(x:ℝ):ℝ:=
  T.f x-(T.f 0/S.trial.f 0)*S.trial.f x

def resMass{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial):ℝ:=∫x,residual S T x^2

lemma residual_meas{κ φ a:ℝ}(S:PositiveState κ φ a)(T:Trial):Measurable (residual S T):=by
  have V:Measurable T.v:=by rw [show T.v=deriv T.f from funext (fun x=>(T.jet x).deriv.symm)];exact measurable_deriv _
  have F:Continuous T.f:=continuous_iff_continuousAt.mpr (fun x=>(T.jet x).continuousAt)
  have L:Continuous (logSlope S):=continuous_iff_continuousAt.mpr (fun x=>(log_slope_jet S x).continuousAt)
  exact V.add (L.measurable.mul F.measurable)

lemma compact_mass{R:ℝ}(H:0<R):volume.real (Icc (-R) R)=2*R:=by
  rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  ring

lemma compact_abs_L1{R:ℝ}{f:ℝ→ℝ}(H:0<R)(F:Measurable f)(I:Integrable (fun x=>f x^2)):
    IntegrableOn (fun x=>|f x|) (Icc (-R) R):=by
  let μ:=volume.restrict (Icc (-R) R)
  have C:Integrable (fun _:ℝ=>(1:ℝ)) μ:=by
    haveI:IsFiniteMeasure μ:=Real.isFiniteMeasure_restrict_Icc _ _
    exact integrable_const _
  have W:Integrable (fun x=>f x^2) μ:=I.integrableOn
  apply ((C.add W).div_const 2).mono' F.abs.aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    rw [Real.norm_eq_abs,abs_abs]
    change |f x|≤(1+f x^2)/2
    nlinarith [sq_abs (f x),sq_nonneg (|f x|-1)])

lemma compact_Cauchy{R:ℝ}{f:ℝ→ℝ}(H:0<R)(F:Measurable f)(I:Integrable (fun x=>f x^2)):
    (∫x in Icc (-R) R,|f x|)^2≤(2*R)*(∫x,f x^2):=by
  let μ:=volume.restrict (Icc (-R) R)
  haveI:IsFiniteMeasure μ:=Real.isFiniteMeasure_restrict_Icc _ _
  have L:Integrable (fun x=>|f x|) μ:=compact_abs_L1 H F I
  have Q:Integrable (fun x=>f x^2) μ:=I.integrableOn
  let M:=2*R
  have M0:0<M:=by unfold M;positivity
  let v:ℝ:=∫x,|f x| ∂μ
  let c:=v/M
  have A:Integrable (fun x=> (|f x|-c)^2) μ:=by
    have T (x:ℝ):(|f x|-c)^2=f x^2-2*c*|f x|+c^2:=by nlinarith only [sq_abs (f x)]
    simp_rw [T]
    exact (Q.sub (L.const_mul (2*c))).add (integrable_const _)
  have E:0≤∫x,(|f x|-c)^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have T (x:ℝ):(|f x|-c)^2=f x^2-2*c*|f x|+c^2:=by nlinarith only [sq_abs (f x)]
  simp_rw [T] at E
  have E1:=integral_add (Q.sub (L.const_mul (2*c))) (integrable_const (c^2))
  have E2:=integral_sub Q (L.const_mul (2*c))
  simp only [Pi.sub_apply] at E1 E2
  rw [E1,E2,integral_const_mul,integral_const,smul_eq_mul] at E
  have U:μ.real univ=M:=by unfold μ M;rw [measureReal_def,Measure.restrict_apply_univ,←measureReal_def,compact_mass H]
  rw [U] at E
  change 0≤(∫x,f x^2 ∂μ)-2*c*v+M*c^2 at E
  have B:M*((∫x,f x^2 ∂μ)-2*c*v+M*c^2)=M*(∫x,f x^2 ∂μ)-v^2:=by unfold c;field_simp [M0.ne'];ring
  have C:=mul_nonneg M0.le E
  rw [B] at C
  have D:(∫x,f x^2 ∂μ)≤∫x,f x^2:=setIntegral_le_integral I (Eventually.of_forall (fun _=>sq_nonneg _))
  exact (sub_nonneg.mp C).trans (mul_le_mul_of_nonneg_left D M0.le)

lemma quotientD_on_compact{κ φ a R m:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)(H:0<R)
    (S:PositiveState κ φ a)(T:Trial)(M:0 < m)(U:∀x∈Icc (-R) R,m ≤ S.trial.f x):
    IntegrableOn (quotientD S T) (Icc (-R) R):=by
  have I:=compact_abs_L1 H (residual_meas S T) (residual_L1_sq K P A S T)
  let μ:=volume.restrict (Icc (-R) R)
  have C:Continuous S.trial.f:=continuous_iff_continuousAt.mpr (fun x=>(S.trial.jet x).continuousAt)
  have F:Measurable (quotientD S T):=(residual_meas S T).div C.measurable
  apply (I.div_const m).mono' F.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x X
  rw [Real.norm_eq_abs,quotientD,abs_div,abs_of_pos (S.positive x)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) M (U x X)

lemma quotient_local_abs{κ φ a R m:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)(H:0<R)
    (S:PositiveState κ φ a)(T:Trial)(M:0 < m)(U:∀x∈Icc (-R) R,m ≤ S.trial.f x)
    {x:ℝ}(X:x∈Icc (-R) R):
    |quotient S T x-quotient S T 0|≤(∫y in Icc (-R) R,|residual S T y|)/m:=by
  have I:=quotientD_on_compact K P A H S T M U
  have W:uIoc 0 x⊆Icc (-R) R:=by
    have O:0∈Icc (-R) R:=⟨by linarith, H.le⟩
    exact uIoc_subset_uIcc.trans (uIcc_subset_Icc O X)
  have J:IntervalIntegrable (quotientD S T) volume 0 x:=intervalIntegrable_iff.mpr (I.mono_set W)
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>quotient_jet S T y) J
  rw [←E,←Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have L:IntegrableOn (fun y=>|residual S T y|) (Icc (-R) R):=
    compact_abs_L1 H (residual_meas S T) (residual_L1_sq K P A S T)
  have B:(∫y in Icc (-R) R,‖quotientD S T y‖)≤∫y in Icc (-R) R,|residual S T y|/m:=by
    apply setIntegral_mono_on I.norm (L.div_const m) measurableSet_Icc
    intro y Y
    rw [Real.norm_eq_abs,quotientD,abs_div,abs_of_pos (S.positive y)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) M (U y Y)
  exact (setIntegral_mono_set I.norm (Eventually.of_forall (fun _=>norm_nonneg _)) (Eventually.of_forall (fun _ Y=>W Y))).trans (B.trans_eq (integral_div _ _))

theorem local_stability{κ φ a R:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)(H:0<R)
    (S:PositiveState κ φ a):∃C:ℝ,0≤C ∧ ∀T:Trial,∀x∈Icc (-R) R,diff S T x^2≤C*resMass S T:=by
  have F:Continuous S.trial.f:=continuous_iff_continuousAt.mpr (fun x=>(S.trial.jet x).continuousAt)
  have W:(Icc (-R) R).Nonempty:=⟨0,by constructor <;>linarith⟩
  obtain ⟨l,L,LM⟩:=isCompact_Icc.exists_isMinOn W F.continuousOn
  obtain ⟨h,Hx,HM⟩:=isCompact_Icc.exists_isMaxOn W F.continuousOn
  let m:=S.trial.f l
  let b:=S.trial.f h
  have M:0 < m:=S.positive _
  have B:0 < b:=S.positive _
  have U:∀x∈Icc (-R) R,m ≤ S.trial.f x:=fun x X=>LM X
  have V:∀x∈Icc (-R) R,S.trial.f x ≤ b:=fun x X=>HM X
  refine ⟨b^2/m^2*(2*R),by positivity,?_⟩
  intro T x X
  have J:=quotient_local_abs K P A H S T M U X
  have E:diff S T x=(quotient S T x-quotient S T 0)*S.trial.f x:=by
    unfold diff quotient
    field_simp [(S.positive x).ne',(S.positive 0).ne']
  rw [E,mul_pow]
  have L:(0:ℝ)≤∫y in Icc (-R) R,|residual S T y|:=integral_nonneg (fun _=>abs_nonneg _)
  have S1:=pow_le_pow_left₀ (abs_nonneg _) J 2
  rw [sq_abs,div_pow] at S1
  have S2:=pow_le_pow_left₀ (S.positive x).le (V x X) 2
  have Z:=mul_le_mul S1 S2 (sq_nonneg _) (by positivity)
  have C:=compact_Cauchy H (residual_meas S T) (residual_L1_sq K P A S T)
  have Q:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right C (sq_nonneg m)) (sq_nonneg b)
  exact (Z.trans Q).trans_eq (by unfold resMass;ring)

#print axioms compact_Cauchy
#print axioms local_stability
end AdS5CFT4.Localization.LadderBirman
