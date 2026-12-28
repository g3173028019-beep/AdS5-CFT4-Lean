import AdS5CFT4.Perturbative.QSCOmegaRealMomentPair
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Actual moving-diagonal PV integral on a finite cut. Translate
the singularity to a fixed origin before dominated convergence,
rather than pretending |x-y|^-1/2 has a common pointwise bound
as x moves through a branch point. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

def omegaClamp(a b x:ℝ):ℝ:=max a (min b x)

theorem omega_clamp_mem(a b x:ℝ)(A:a≤b):omegaClamp a b x∈Icc a b:=
  ⟨le_max_left _ _,max_le A (min_le_left _ _)⟩

theorem omega_clamp_self(a b x:ℝ)(X:x∈Icc a b):omegaClamp a b x=x:=by
  unfold omegaClamp
  rw [min_eq_right X.2,max_eq_right X.1]

theorem omega_clamp_cont(a b:ℝ):Continuous (omegaClamp a b):=by
  unfold omegaClamp
  fun_prop

def omegaExtend(a b:ℝ)(F:ℝ→Mat4):ℝ→Mat4:=F∘omegaClamp a b

theorem omega_extend_cont(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(H:ContinuousOn F (Icc a b)):
    Continuous (omegaExtend a b F):=
  H.comp_continuous (omega_clamp_cont a b) (fun x=>omega_clamp_mem a b x A)

theorem omega_extend_eq(a b:ℝ)(F:ℝ→Mat4)(x:ℝ)(X:x∈Icc a b):
    omegaExtend a b F x=F x:=by unfold omegaExtend; simp only [Function.comp_apply,omega_clamp_self a b x X]

def omegaShiftAtom(a b:ℝ)(F:ℝ→Mat4)(x:ℝ):ℝ→Mat4:=
  (Icc (a-x) (b-x)).indicator (fun v=>omegaSubPV (omegaExtend a b F) x (v+x))

theorem omega_shift_measure(a b:ℝ)(F:ℝ→Mat4)(x:ℝ)(X:x∈Icc a b):
    (∫y,omegaSubPV F x y ∂cutMeasure a b)=
      ∫v,omegaShiftAtom a b F x v ∂cutMeasure (-(b-a)) (b-a):=by
  have A:a≤b:=X.1.trans X.2
  have B:a-x≤b-x:=sub_le_sub_right A _
  have H:=intervalIntegral.integral_comp_add_right (a:=a-x) (b:=b-x)
    (omegaSubPV F x) x
  rw [sub_add_cancel,sub_add_cancel,intervalIntegral.integral_of_le A,
    intervalIntegral.integral_of_le B,←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc] at H
  unfold omegaShiftAtom cutMeasure
  rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (show Icc (a-x) (b-x)⊆Icc (-(b-a)) (b-a) from
      fun _ Y=>⟨by linarith [Y.1,X.2],by linarith [Y.2,X.1]⟩)]
  rw [←H]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v V
  unfold omegaSubPV
  dsimp only
  have T:v+x∈Icc a b:=⟨by linarith [V.1],by linarith [V.2]⟩
  rw [omega_extend_eq a b F x X,omega_extend_eq a b F _ T]

theorem omega_shift_measurable(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(H:ContinuousOn F (Icc a b))(x:ℝ):
    Measurable (omegaShiftAtom a b F x):=by
  have E:=omega_extend_cont a b A F H
  unfold omegaShiftAtom omegaSubPV
  apply Measurable.indicator _ measurableSet_Icc
  have M:Measurable (fun v:ℝ=>((x:ℂ)-((v+x:ℝ):ℂ))⁻¹):=
    (measurable_const.sub (Complex.continuous_ofReal.measurable.comp (measurable_id.add_const x))).inv
  have L:Measurable (fun v:ℝ=>omegaExtend a b F (v+x)-omegaExtend a b F x):=
    ((E.measurable.comp (measurable_id.add_const x)).sub measurable_const)
  exact M.smul L

theorem omega_shift_bound(a b:ℝ)(F:ℝ→Mat4)(M:ℝ)(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|)
    (x:ℝ)(X:x∈Icc a b)(v:ℝ):
    ‖omegaShiftAtom a b F x v‖≤M*omegaHalfSing v:=by
  by_cases V:v∈Icc (a-x) (b-x)
  · rw [omegaShiftAtom,indicator_of_mem V]
    have T:v+x∈Icc a b:=⟨by linarith [V.1],by linarith [V.2]⟩
    have E:omegaSubPV (omegaExtend a b F) x (v+x)=omegaSubPV F x (v+x):=by
      unfold omegaSubPV
      rw [omega_extend_eq a b F x X,omega_extend_eq a b F _ T]
    rw [E]
    simpa only [add_sub_cancel_right] using omega_sub_holder_bound F x (v+x) M M0 (H x X _ T)
  · rw [omegaShiftAtom,indicator_of_notMem V,norm_zero]
    exact mul_nonneg M0 (omega_half_nonneg v)

theorem omega_shift_raw_cont(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(H:ContinuousOn F (Icc a b))(v:ℝ):
    Continuous (fun x=>omegaSubPV (omegaExtend a b F) x (v+x)):=by
  have E:=omega_extend_cont a b A F H
  have K:(fun x:ℝ=>((x:ℂ)-((v+x:ℝ):ℂ))⁻¹)=(fun _=> (-(v:ℂ))⁻¹):=by
    funext x
    congr 1
    push_cast
    ring
  unfold omegaSubPV
  rw [show (fun x:ℝ=>((x:ℂ)-((v+x:ℝ):ℂ))⁻¹ • (omegaExtend a b F (v+x)-omegaExtend a b F x))=
    (fun x:ℝ=>(-(v:ℂ))⁻¹ • (omegaExtend a b F (v+x)-omegaExtend a b F x)) from by
      funext x;rw [congrFun K x]]
  exact (continuous_const (y:=(-(v:ℂ))⁻¹)).smul ((E.comp (continuous_const.add continuous_id)).sub E)

theorem omega_shift_tendsto(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(H:ContinuousOn F (Icc a b))
    (x v:ℝ)(V:v≠a-x)(W:v≠b-x):
    Tendsto (fun z=>omegaShiftAtom a b F z v) (𝓝 x) (𝓝 (omegaShiftAtom a b F x v)):=by
  by_cases D:v∈Icc (a-x) (b-x)
  · have J:∀ᶠz:ℝ in 𝓝 x,a-z<v:=((continuous_const.sub continuous_id).continuousAt.eventually_lt continuousAt_const)
      (lt_of_le_of_ne D.1 (Ne.symm V))
    have K:∀ᶠz:ℝ in 𝓝 x,v<b-z:=continuousAt_const.eventually_lt (continuous_const.sub continuous_id).continuousAt
      (lt_of_le_of_ne D.2 W)
    rw [omegaShiftAtom,indicator_of_mem D]
    apply (omega_shift_raw_cont a b A F H v).continuousAt.tendsto.congr'
    filter_upwards [J,K] with z Z Y
    change omegaSubPV (omegaExtend a b F) z (v+z)=omegaShiftAtom a b F z v
    rw [omegaShiftAtom,indicator_of_mem (show v∈Icc (a-z) (b-z) from ⟨Z.le,Y.le⟩)]
  · have L:v<a-x∨b-x<v:=by
      simp only [mem_Icc,not_and_or,not_le] at D
      exact D
    have J:∀ᶠz:ℝ in 𝓝 x,v∉Icc (a-z) (b-z):=by
      rcases L with L|L
      · filter_upwards [continuousAt_const.eventually_lt (continuous_const.sub continuous_id).continuousAt L] with z Z
        exact fun Y=>not_lt_of_ge Y.1 Z
      · filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually_lt continuousAt_const L] with z Z
        exact fun Y=>not_lt_of_ge Y.2 Z
    rw [omegaShiftAtom,indicator_of_notMem D]
    apply tendsto_const_nhds.congr'
    filter_upwards [J] with z Z
    change (0:Mat4)=omegaShiftAtom a b F z v
    rw [omegaShiftAtom,indicator_of_notMem Z]

#print axioms omega_shift_measure
#print axioms omega_shift_bound
#print axioms omega_shift_tendsto
end AdS5CFT4.Perturbative.QSC.MixedQ
