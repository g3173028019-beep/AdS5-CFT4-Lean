import AdS5CFT4.Perturbative.QSCOmegaClosedBankLimits

/-! Genuine simultaneous tangential/normal Cauchy residual.
Translate the movable real singularity before taking the full
complex boundary limit; the same half-Hölder integrable
majorant is then independent of both moving coordinates. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

def omegaSubComplex(F:ℝ→Mat4)(x e y:ℝ):Mat4:=
  ((((x:ℂ)+I*(e:ℂ))-(y:ℂ))⁻¹) • (F y-F x)
def omegaShiftComplex(a b:ℝ)(F:ℝ→Mat4)(x e:ℝ):ℝ→Mat4:=
  (Icc (a-x) (b-x)).indicator (fun v=>omegaSubComplex (omegaExtend a b F) x e (v+x))

theorem omega_shift_complex_zero(a b:ℝ)(F:ℝ→Mat4)(x:ℝ):
    omegaShiftComplex a b F x 0=omegaShiftAtom a b F x:=by
  unfold omegaShiftComplex omegaShiftAtom omegaSubComplex omegaSubPV
  simp

theorem omega_shift_complex_measure(a b:ℝ)(F:ℝ→Mat4)(x e:ℝ)(X:x∈Icc a b):
    (∫y,omegaSubComplex F x e y ∂cutMeasure a b)=
      ∫v,omegaShiftComplex a b F x e v ∂cutMeasure (-(b-a)) (b-a):=by
  have A:a≤b:=X.1.trans X.2
  have B:a-x≤b-x:=sub_le_sub_right A _
  have H:=intervalIntegral.integral_comp_add_right (a:=a-x) (b:=b-x)
    (omegaSubComplex F x e) x
  rw [sub_add_cancel,sub_add_cancel,intervalIntegral.integral_of_le A,
    intervalIntegral.integral_of_le B,←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc] at H
  unfold omegaShiftComplex cutMeasure
  rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (show Icc (a-x) (b-x)⊆Icc (-(b-a)) (b-a) from
      fun _ Y=>⟨by linarith [Y.1,X.2],by linarith [Y.2,X.1]⟩)]
  rw [←H]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v V
  unfold omegaSubComplex
  dsimp only
  have T:v+x∈Icc a b:=⟨by linarith [V.1],by linarith [V.2]⟩
  rw [omega_extend_eq a b F x X,omega_extend_eq a b F _ T]

theorem omega_shift_complex_meas(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(H:ContinuousOn F (Icc a b))(x e:ℝ):
    Measurable (omegaShiftComplex a b F x e):=by
  have E:=omega_extend_cont a b A F H
  unfold omegaShiftComplex omegaSubComplex
  apply Measurable.indicator _ measurableSet_Icc
  have M:Measurable (fun v:ℝ=>(((x:ℂ)+I*(e:ℂ))-((v+x:ℝ):ℂ))⁻¹):=
    (measurable_const.sub (Complex.continuous_ofReal.measurable.comp (measurable_id.add_const x))).inv
  have N:Measurable (fun v:ℝ=>omegaExtend a b F (v+x)-omegaExtend a b F x):=
    (E.measurable.comp (measurable_id.add_const x)).sub measurable_const
  exact M.smul N

theorem omega_shift_complex_bound(a b:ℝ)(F:ℝ→Mat4)(M:ℝ)(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|)
    (x e:ℝ)(X:x∈Icc a b)(v:ℝ):
    ‖omegaShiftComplex a b F x e v‖≤M*omegaHalfSing v:=by
  by_cases V:v∈Icc (a-x) (b-x)
  · rw [omegaShiftComplex,indicator_of_mem V]
    have T:v+x∈Icc a b:=⟨by linarith [V.1],by linarith [V.2]⟩
    have E:omegaSubComplex (omegaExtend a b F) x e (v+x)=omegaCauchyAtom (fun y=>F y-F x) ((x:ℂ)+I*(e:ℂ)) (v+x):=by
      unfold omegaSubComplex omegaCauchyAtom
      rw [omega_extend_eq a b F x X,omega_extend_eq a b F _ T]
    rw [E]
    have K:=omega_endpoint_cauchy_bound (fun y=>F y-F x) x (v+x) e M (sub_self _) M0
      (by simpa only [sub_self,sub_zero,add_sub_cancel_right] using H x X _ T)
    simpa only [add_sub_cancel_right] using K
  · rw [omegaShiftComplex,indicator_of_notMem V,norm_zero]
    exact mul_nonneg M0 (omega_half_nonneg v)

theorem omega_shift_complex_contAt(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(H:ContinuousOn F (Icc a b))
    (x v:ℝ)(V:v≠0):
    ContinuousAt (fun p:ℝ×ℝ=>omegaSubComplex (omegaExtend a b F) p.1 p.2 (v+p.1)) (x,0):=by
  have E:=omega_extend_cont a b A F H
  have K:Continuous (fun p:ℝ×ℝ=>(((p.1:ℝ):ℂ)+I*((p.2:ℝ):ℂ))-((v+p.1:ℝ):ℂ)):=by fun_prop
  have L:ContinuousAt (fun p:ℝ×ℝ=>((((p.1:ℝ):ℂ)+I*((p.2:ℝ):ℂ))-((v+p.1:ℝ):ℂ))⁻¹) (x,0):=
    K.continuousAt.inv₀ (by push_cast;simp;exact_mod_cast V)
  exact L.smul (((E.comp (continuous_const.add continuous_fst)).sub (E.comp continuous_fst)).continuousAt)

theorem omega_shift_complex_tendsto(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(H:ContinuousOn F (Icc a b))
    (x v:ℝ)(V:v≠a-x)(W:v≠b-x)(N:v≠0):
    Tendsto (fun p:ℝ×ℝ=>omegaShiftComplex a b F p.1 p.2 v)
      (𝓝 (x,0)) (𝓝 (omegaShiftAtom a b F x v)):=by
  by_cases J:v∈Icc (a-x) (b-x)
  · have L:∀ᶠp:ℝ×ℝ in 𝓝 (x,(0:ℝ)),a-p.1<v:=
      ((continuous_const.sub continuous_fst).continuousAt.eventually_lt continuousAt_const)
        (lt_of_le_of_ne J.1 V.symm)
    have R:∀ᶠp:ℝ×ℝ in 𝓝 (x,(0:ℝ)),v<b-p.1:=
      continuousAt_const.eventually_lt (continuous_const.sub continuous_fst).continuousAt
        (lt_of_le_of_ne J.2 W)
    rw [omegaShiftAtom,indicator_of_mem J]
    have T:omegaSubComplex (omegaExtend a b F) x 0 (v+x)=omegaSubPV (omegaExtend a b F) x (v+x):=by
      simp [omegaSubComplex,omegaSubPV]
    rw [←T]
    apply (omega_shift_complex_contAt a b A F H x v N).tendsto.congr'
    filter_upwards [L,R] with p P1 P2
    change omegaSubComplex (omegaExtend a b F) p.1 p.2 (v+p.1)=omegaShiftComplex a b F p.1 p.2 v
    rw [omegaShiftComplex,indicator_of_mem (show v∈Icc (a-p.1) (b-p.1) from ⟨P1.le,P2.le⟩)]
  · have L:v<a-x∨b-x<v:=by simpa only [mem_Icc,not_and_or,not_le] using J
    have U:∀ᶠp:ℝ×ℝ in 𝓝 (x,(0:ℝ)),v∉Icc (a-p.1) (b-p.1):=by
      rcases L with L|L
      · filter_upwards [continuousAt_const.eventually_lt (continuous_const.sub continuous_fst).continuousAt L] with p P
        exact fun Y=>not_lt_of_ge Y.1 P
      · filter_upwards [(continuous_const.sub continuous_fst).continuousAt.eventually_lt continuousAt_const L] with p P
        exact fun Y=>not_lt_of_ge Y.2 P
    rw [omegaShiftAtom,indicator_of_notMem J]
    apply tendsto_const_nhds.congr'
    filter_upwards [U] with p P
    change (0:Mat4)=omegaShiftComplex a b F p.1 p.2 v
    rw [omegaShiftComplex,indicator_of_notMem P]

#print axioms omega_shift_complex_measure
#print axioms omega_shift_complex_bound
#print axioms omega_shift_complex_tendsto
end AdS5CFT4.Perturbative.QSC.MixedQ
