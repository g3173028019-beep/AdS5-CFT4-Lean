import AdS5CFT4.Perturbative.IIBCutCartesianPolar

/-! The original, measured ten-dimensional two-positive-energy window
is exactly equal to its two shell constraints and angular measure,
including the non-constant radial Jacobian. Shrinking a,b to 0 gives the
density in IIBCutShellMeasure phaseMeasure. No formal delta calculus. -/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Metric Real Filter
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure sphere8_area)
open scoped ENNReal Topology

theorem actual_cut_window {Q:ℝ}(hq:0<Q){U:Set (ℝ×ℝ)}(hm:MeasurableSet U)(hu:U⊆target Q)
    (F:P10→ℝ≥0∞)(fm:Measurable F):
    (∫⁻p in cartWindow Q U,F p)=
      ∫⁻ω:Sphere8,∫⁻c in U,ENNReal.ofReal (shellDensity Q c)*
        F ((shellInv Q c).1,(shellInv Q c).2 • ω.val) ∂volume ∂sphere8Measure:=by
  rw [←lintegral_indicator (cartWindow_meas Q hm),cartesian_polar _ (fm.indicator (cartWindow_meas Q hm))]
  apply lintegral_congr
  intro ω
  have E:(∫⁻x:ℝ×ℝ in univ×ˢ Ioi (0:ℝ),ENNReal.ofReal (x.2^8)*
      (cartWindow Q U).indicator F (x.1,x.2 • ω.val))=
    ∫⁻x:ℝ×ℝ in univ×ˢ Ioi (0:ℝ),(window Q U).indicator
      (fun x=>ENNReal.ofReal (x.2^8)*F (x.1,x.2•ω.val)) x:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with x hx
    have J:=cartWindow_pull Q U ω hx.2
    by_cases h:x∈window Q U
    · rw [indicator_of_mem (J.mpr h),indicator_of_mem h]
    · rw [indicator_of_notMem (fun h' => h (J.mp h')),indicator_of_notMem h,mul_zero]
  rw [E,lintegral_indicator (window_meas Q hm),Measure.restrict_restrict (window_meas Q hm)]
  have S:window Q U ∩ (univ×ˢ Ioi (0:ℝ))=window Q U:=inter_eq_left.mpr (fun x hx=>⟨mem_univ _,hx.1.2.2⟩)
  rw [S,true_shell_change hq hm hu (fun x=>F (x.1,x.2•ω.val))]

theorem phase_is_onShell {Q:ℝ}(hq:0<Q):
    (phaseMeasure Q) {p|¬ onShell Q p}=0:=by
  have M:MeasurableSet {p:P10|onShell Q p}:=by
    have A:Continuous (fun p:P10=>massSq p):=by unfold massSq;fun_prop
    have B:Continuous (fun p:P10=>massSq (total Q-p)):=A.comp (continuous_const.sub continuous_id)
    have F:Continuous (fun p:P10=>(total Q-p).1):=continuous_fst.comp (continuous_const.sub continuous_id)
    unfold onShell
    exact (isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_fst).measurableSet.inter
      ((isOpen_lt (continuous_const (y:=(0:ℝ))) F).measurableSet.inter
        ((isClosed_eq A continuous_const).measurableSet.inter (isClosed_eq B continuous_const).measurableSet))
  have M':MeasurableSet {p:P10|¬ onShell Q p}:=M.compl
  unfold phaseMeasure
  rw [smul_apply,Measure.map_apply (momentum_cont Q).measurable M']
  have E:momentum Q⁻¹' {p|¬ onShell Q p}=∅:=by
    ext ω
    simp [momentum_shell hq ω]
  rw [E,measure_empty,smul_zero]

#print axioms actual_cut_window
#print axioms phase_is_onShell
end AdS5CFT4.Perturbative.IIBCut
