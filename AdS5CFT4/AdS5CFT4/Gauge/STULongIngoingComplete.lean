import AdS5CFT4.Gauge.STULongIngoingBasis
import AdS5CFT4.Gauge.STULongFuchsConverse
import AdS5CFT4.Gauge.STULongFuchsKernelComplete
import AdS5CFT4.Gauge.FuchsTaylorUnique
/-! Completeness of the constructed six modes within the
actual analytic weighted ingoing gauge. The exterior
differential equation enforces the horizon residue, rather
than assuming an extra indicial condition by hand. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
theorem actual_matched_germ{Q:Charge}{h:ℝ}(hp:0<h){qp:∀i,0≤Q i}
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    {y u:ℝ→State15}(Y:AnalyticAt ℝ y 0)
    (J:∀r:ℝ,h<r→HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r)
    {δ:ℝ}(dp:0<δ)(M:EqOn u (frobState Q h s y) (Ioo h (h+δ))):
    ∀ᶠ t in 𝓝[>] (0:ℝ),HasDerivAt y (deriv y t) t∧
      t • deriv y t=fuchsOperator Q h s (k:ℂ) (h+t) (y t):=by
  filter_upwards [Ioo_mem_nhdsGT dp,Y.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with t T A
  have R:h+t∈Ioo h (h+δ):=⟨by linarith [T.1],by linarith [T.2]⟩
  have D:=A.differentiableAt.hasDerivAt
  have E:∀ᶠ x in 𝓝 (h+t),frobState Q h s y x=u x:=by
    filter_upwards [isOpen_Ioo.mem_nhds R] with x X
    exact (M X).symm
  have F:HasDerivAt (frobState Q h s y)
      (physSlope Q h qp s (k:ℂ) (h+t,frobState Q h s y (h+t))) (h+t):=by
    rw [←M R]
    exact (J (h+t) R.1).congr_of_eventuallyEq E
  have U:=actual_frob_converse hp R.1 qp temp hs hk (y:=y) (dy:=deriv y t)
    (by simpa only [add_sub_cancel_left] using D) F
  exact ⟨D,by simpa only [add_sub_cancel_left] using U⟩
theorem translate_continuous {E:Type*} [TopologicalSpace E] {f:ℝ→E}{h:ℝ}(C:ContinuousAt f h):
    ContinuousAt (fun t:ℝ=>f (h+t)) 0:=by
  have H:ContinuousAt (fun t:ℝ=>h+t) 0:=by fun_prop
  exact ContinuousAt.comp (by rw [add_zero]; exact C) H
theorem actual_germ_residue{Q:Charge}{h:ℝ}(hp:0<h){qp:∀i,0≤Q i}
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    {y:ℝ→State15}(Y:AnalyticAt ℝ y 0)
    (J:∀ᶠ t in 𝓝[>] (0:ℝ),HasDerivAt y (deriv y t) t∧
      t • deriv y t=fuchsOperator Q h s (k:ℂ) (h+t) (y t)):
    fuchsOperator Q h s (k:ℂ) h (y 0)=0:=by
  have C:ContinuousAt (fun t:ℝ=>fuchsOperator Q h s (k:ℂ) (h+t)) 0:=translate_continuous (fuchs_operator_analytic hp qp temp hs hk).continuousAt
  have L:ContinuousAt (fun t:ℝ=>t • deriv y t) 0:=continuousAt_id.smul Y.deriv.continuousAt
  have R:ContinuousAt (fun t=>fuchsOperator Q h s (k:ℂ) (h+t) (y t)) 0:=C.clm_apply Y.continuousAt
  have L0:=L.continuousWithinAt (s:=Ioi (0:ℝ)).tendsto
  have R0:=R.continuousWithinAt (s:=Ioi (0:ℝ)).tendsto
  have EQ:=tendsto_nhds_unique_of_eventuallyEq L0 R0
    (J.mono fun _ H=>H.2)
  simp only [zero_smul,add_zero] at EQ
  exact EQ.symm
theorem actual_ingoing_class_complete{Q:Charge}{h:ℝ}(hp:0<h){qp:∀i,0≤Q i}
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    (B:IngoingBasis Q h qp s (k:ℂ)){y u:ℝ→State15}(Y:AnalyticAt ℝ y 0)
    (J:∀r:ℝ,h<r→HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r)
    {δ:ℝ}(dp:0<δ)(M:EqOn u (frobState Q h s y) (Ioo h (h+δ))):
    EqOn u (horizonCombo B.u (seedRead (y 0))) (Ioi h):=by
  let c:=seedRead (y 0)
  let z:=horizonCombo B.y c
  have Z:AnalyticAt ℝ z 0:=ingoing_combo_analytic B c
  have E:=actual_matched_germ hp temp hs hk Y J dp M
  have F:=actual_matched_germ hp temp hs hk Z
    (fun r hr=>ingoing_combo_evolve B c hr) B.δpos (actual_ingoing_combo_match B c)
  have y0:=physical_kernel_complete hp qp temp hs hk (y 0) (actual_germ_residue hp (qp:=qp) temp hs hk Y E)
  have z0:=physical_kernel_complete hp qp temp hs hk (z 0) (actual_germ_residue hp (qp:=qp) temp hs hk Z F)
  have R:seedRead (z 0)=c:=funext (ingoing_combo_seed_read B c)
  rw [R] at z0
  have D:y 0=z 0:=y0.trans z0.symm
  let A:=fun t:ℝ=>fuchsOperator Q h s (k:ℂ) (h+t)
  have C:ContinuousAt A 0:=translate_continuous (fuchs_operator_analytic hp qp temp hs hk).continuousAt
  have N:∀n≥1,IsUnit (FuchsTaylor.shift (A 0) n):=by
    intro n hn
    simpa [A] using physical_shift_unit hp qp temp hs hk n hn
  have H:∀ᶠ t in 𝓝[>] (0:ℝ),HasDerivAt (fun t=>y t-z t) (deriv y t-deriv z t) t∧
      t • (deriv y t-deriv z t)=A t (y t-z t):=by
    filter_upwards [E,F] with t e f
    refine ⟨e.1.sub f.1,?_⟩
    rw [smul_sub,e.2,f.2,map_sub]
  obtain ⟨ε,εp,Hε⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp H
  have U:=actual_fuchs_zero_germ C N (Y.sub Z) (sub_eq_zero.mpr D) εp Hε
  have P:∀ᶠ t in 𝓝[>] (0:ℝ),y t=z t:=by
    filter_upwards [U.filter_mono nhdsWithin_le_nhds] with t H
    exact sub_eq_zero.mp H
  have I:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (min δ B.δ) :=
    Ioo_mem_nhdsGT (lt_min dp B.δpos)
  obtain ⟨t,T,Et⟩:=(I.and P).exists
  let r:=h+t
  have rH:h<r:=by dsimp [r];linarith [T.1]
  have r1:r∈Ioo h (h+δ):=⟨rH,by dsimp [r];linarith [T.2.trans_le (min_le_left δ B.δ)]⟩
  have r2:r∈Ioo h (h+B.δ):=⟨rH,by dsimp [r];linarith [T.2.trans_le (min_le_right δ B.δ)]⟩
  have V:u r=horizonCombo B.u c r:=by
    rw [M r1,actual_ingoing_combo_match B c r2]
    funext i
    simp only [frobState,r,add_sub_cancel_left,Et,z]
  exact actual_full_exterior_unique hp rH qp temp hs.ne' hk u (horizonCombo B.u c)
    J (fun r hr=>ingoing_combo_evolve B c hr) V
#print axioms actual_ingoing_class_complete
end AdS5CFT4.Gauge.STULongDual
