import AdS5CFT4.Localization.CircleLadderCrossed
/-! Actual sum of the three Wick pairings on the four-ordered circle.
The crossed ladder is not inferred from a cyclic volume assumption. -/
noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.CircleLadder
theorem triangle_integrable (f:ℝ×ℝ→ℝ)(C:Continuous f){T:ℝ}(T0:0≤T):
    IntervalIntegrable (fun x↦∫y in (0:ℝ)..x,f (x,y)) volume 0 T:=by
  let μ:=volume.restrict (Ioc (0:ℝ) T)
  let mask: Set (ℝ×ℝ):={p|p.2≤p.1}
  have M:MeasurableSet mask:=measurableSet_le measurable_snd measurable_fst
  let g:=mask.indicator f
  have I0:Integrable f (μ.prod μ):=by
    unfold μ
    rw [Measure.prod_restrict]
    exact (C.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have I:Integrable g (μ.prod μ):=I0.indicator M
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T0]
  apply I.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x X
  change (∫y,g (x,y) ∂μ)=_
  have E:(fun y↦g (x,y))=(Iic x).indicator (fun y↦f (x,y)):=by
    funext y;rfl
  rw [E,MeasureTheory.integral_indicator measurableSet_Iic]
  unfold μ
  rw [Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioc_of_le X.2,integral_of_le X.1.le]
theorem cross_sum {f:ℝ→ℝ}(C:Continuous f){T:ℝ}(T0:0≤T):
    pair12 f T+pair13 f T+pair14 f T=(prim (prim f) T)^2/2:=by
  let G:=prim (prim f)
  have GC:Continuous G:=prim_cont (prim_cont C)
  let A:ℝ→ℝ:=fun a↦prim f a*G a
  let B:ℝ→ℝ:=fun a↦∫b in (0:ℝ)..a,f (a-b)*G b
  let D:ℝ→ℝ:=fun a↦∫b in (0:ℝ)..a,f (a-b)*G (a-b)
  have IA:IntervalIntegrable A volume 0 T:=((prim_cont C).mul GC).intervalIntegrable _ _
  have IB:IntervalIntegrable B volume 0 T:=triangle_integrable _ ((C.comp (continuous_fst.sub continuous_snd)).mul (GC.comp continuous_snd)) T0
  have ID:IntervalIntegrable D volume 0 T:=triangle_integrable _ ((C.mul GC).comp (continuous_fst.sub continuous_snd)) T0
  have E(a:ℝ):(∫c in (0:ℝ)..a,f (a-c)*(G a-G c-G (a-c)))=A a-B a-D a:=by
    have F:Continuous (fun c:ℝ↦f (a-c)):=C.comp (continuous_const.sub continuous_id)
    have I1:Continuous (fun c:ℝ↦f (a-c)*G a):=F.mul continuous_const
    have I2:Continuous (fun c:ℝ↦f (a-c)*G c):=F.mul GC
    have I3:Continuous (fun c:ℝ↦f (a-c)*G (a-c)):=(C.mul GC).comp (continuous_const.sub continuous_id)
    simp_rw [mul_sub]
    have I12:Continuous (fun c:ℝ↦f (a-c)*G a-f (a-c)*G c):=I1.sub I2
    rw [intervalIntegral.integral_sub (I12.intervalIntegrable _ _) (I3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (I1.intervalIntegrable _ _) (I2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,sub_primitive,sub_zero]
  have P:pair12 f T=∫a in (0:ℝ)..T,B a:=by
    rw [pair12_reduce C T0]
    unfold B
    rw [triangle_swap (fun p:ℝ×ℝ↦f (p.1-p.2)*G p.2)
      ((C.comp (continuous_fst.sub continuous_snd)).mul (GC.comp continuous_snd)) T0]
    apply integral_congr;intro x _;dsimp only
    rw [intervalIntegral.integral_mul_const,shift_primitive]
  have Q:pair14 f T=∫a in (0:ℝ)..T,D a:=pair14_reduce1 C T0
  have R:pair13 f T=(∫a in (0:ℝ)..T,A a)-(∫a in (0:ℝ)..T,B a)-(∫a in (0:ℝ)..T,D a):=by
    rw [pair13_reduce C T0]
    change (∫a in (0:ℝ)..T,∫c in (0:ℝ)..a,f (a-c)*(G a-G c-G (a-c)))=_
    simp_rw [E]
    rw [intervalIntegral.integral_sub (IA.sub IB) ID,intervalIntegral.integral_sub IA IB]
  rw [P,Q,R]
  have J:(∫a in (0:ℝ)..T,A a)=(prim (prim f) T)^2/2:=integral_FG C T
  rw [←J];ring
#print axioms cross_sum
end AdS5CFT4.Localization.CircleLadder
