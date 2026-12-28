import AdS5CFT4.Moduli.DInstantonDualRadial
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
/-! An actual integrated volume-to-boundary identity on every regular
finite coordinate box, with the original measured dual action rather
than an assumed BPS surface expression. This is a verified Stokes
application; the curved UV/IR/source exhaustion used elsewhere is a
distinct boundary geometry, not silently identified with these boxes. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton
open Real Filter Set MeasureTheory Finset
open scoped BigOperators Topology
open AdS5CFT4.Localization.DInstantonCoordinates AdS5CFT4.Localization.DInstantonLaplacian
open AdS5CFT4.Localization.DInstantonBPS

def chartMap(y:J→ℝ):X:=fun i=>y (frameEquiv i)
def chartCurrent(a:X)(g c:ℝ)(j:J)(y:J→ℝ):ℝ:=boundaryCurrent a g c (frameEquiv.symm j) (chartMap y)

theorem boundary_current_C1 {a x:X}{g c:ℝ}(S:0<s x)(G:0<g)(C:0≤c)(Q:q a x≠0)(i:I):
    ContDiffAt ℝ 1 (boundaryCurrent a g c i) x:=by
  have qs:Continuous (q a):=by unfold q form;fun_prop
  have ss:Continuous s:=by unfold s form;fun_prop
  have hp:0<field a g c x:=AdS5CFT4.Localization.DInstantonBPS.positive G C
  have ev:boundaryCurrent a g c i=ᶠ[𝓝 x]
      (fun y=> -fderiv ℝ (field a g c) y (Pi.single i 1)/(s y^4*field a g c y)):=by
    filter_upwards [qs.continuousAt.eventually_ne Q,ss.continuousAt.eventually_ne S.ne'] with y hq hs
    have hpy:0<field a g c y:=AdS5CFT4.Localization.DInstantonBPS.positive G C
    rw [boundaryCurrent,dualCurrent,current_formula hs,partial_from_fderiv ((field_C2 hq).differentiableAt (by norm_num))]
    field_simp [hs,hpy.ne']
  have hd:ContDiffAt ℝ 1 (fun y=>fderiv ℝ (field a g c) y (Pi.single i (1:ℝ))) x:=
    (field_C2 Q).fderiv_right_succ.clm_apply contDiffAt_const
  have hs:ContDiffAt ℝ 1 s x:=by unfold s form;fun_prop
  have hH:ContDiffAt ℝ 1 (field a g c) x:=(field_C2 Q).of_le (by norm_num)
  exact (hd.neg.div ((hs.pow 4).mul hH) (mul_ne_zero (pow_ne_zero 4 S.ne') hp.ne')).congr_of_eventuallyEq ev

theorem chart_current_C1 {a:X}{g c:ℝ}{y:J→ℝ}(S:0<s (chartMap y))(G:0<g)(C:0≤c)(Q:q a (chartMap y)≠0)(j:J):
    ContDiffAt ℝ 1 (chartCurrent a g c j) y:=by
  have h:ContDiffAt ℝ 1 chartMap y:=by unfold chartMap;fun_prop
  exact (boundary_current_C1 S G C Q (frameEquiv.symm j)).comp y h

set_option maxHeartbeats 600000 in
theorem chart_derivative_actual {a:X}{g c:ℝ}{y:J→ℝ}(S:0<s (chartMap y))(G:0<g)(C:0≤c)(Q:q a (chartMap y)≠0)(j:J):
    fderiv ℝ (chartCurrent a g c j) y (Pi.single j 1)=
      derivative (frameEquiv.symm j) (boundaryCurrent a g c (frameEquiv.symm j)) (chartMap y):=by
  have hd:HasDerivAt (fun t:ℝ=>y+t•Pi.single j (1:ℝ)) (Pi.single j 1) 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (Pi.single j (1:ℝ))).const_add y)
  have h:=( (chart_current_C1 S G C Q j).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  have e:(fun t:ℝ=>chartCurrent a g c j (y+t•Pi.single j (1:ℝ)))=
      (fun t=>boundaryCurrent a g c (frameEquiv.symm j) (line (chartMap y) (frameEquiv.symm j) t)):=by
    funext t
    unfold chartCurrent
    congr 1
    ext i
    have eq:frameEquiv i=j↔i=frameEquiv.symm j:=by rw [Equiv.eq_symm_apply]
    simp [chartMap,line,Pi.single_apply,eq_comm]
    have e':j=frameEquiv i↔i=frameEquiv.symm j:=(eq_comm).trans eq
    by_cases hh:i=frameEquiv.symm j
    · rw [if_pos (e'.mpr hh),if_pos hh]
    · rw [if_neg (fun h=>hh (e'.mp h)),if_neg hh]
  change HasDerivAt (fun t=>chartCurrent a g c j (y+t•Pi.single j (1:ℝ))) _ 0 at h
  rw [e] at h
  exact h.deriv.symm

theorem actual_chart_divergence {a:X}{g c:ℝ}{y:J→ℝ}(S:0<s (chartMap y))(G:0<g)(C:0≤c)(Q:q a (chartMap y)≠0):
    (∑j,fderiv ℝ (chartCurrent a g c j) y (Pi.single j 1))=dualDensity a g c (chartMap y):=by
  simp_rw [chart_derivative_actual S G C Q]
  rw [←Equiv.sum_comp frameEquiv (fun j=>derivative (frameEquiv.symm j) (boundaryCurrent a g c (frameEquiv.symm j)) (chartMap y))]
  simpa only [Equiv.symm_apply_apply] using (actual_volume_surface_identity S G C Q).symm

theorem actual_box_action_surface {a:X}{g c:ℝ}{lo hi:J→ℝ}(le:lo≤hi)(G:0<g)(C:0≤c)
    (reg:∀y∈Icc lo hi,0<s (chartMap y)∧q a (chartMap y)≠0):
    (∫y in Icc lo hi,dualDensity a g c (chartMap y))=
      ∑j:J,((∫y in Icc (lo ∘ j.succAbove) (hi ∘ j.succAbove),chartCurrent a g c j (j.insertNth (hi j) y))-
        ∫y in Icc (lo ∘ j.succAbove) (hi ∘ j.succAbove),chartCurrent a g c j (j.insertNth (lo j) y)):=by
  have hc(j:J):ContinuousOn (chartCurrent a g c j) (Icc lo hi):=by
    intro y hy
    exact (chart_current_C1 (reg y hy).1 G C (reg y hy).2 j).continuousAt.continuousWithinAt
  have dc(j:J):ContinuousOn (fun y=>fderiv ℝ (chartCurrent a g c j) y (Pi.single j 1)) (Icc lo hi):=by
    intro y hy
    exact ((chart_current_C1 (reg y hy).1 G C (reg y hy).2 j).fderiv_right (m:=0) (by norm_num) |>.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have integ:IntegrableOn (fun y=>∑j,fderiv ℝ (chartCurrent a g c j) y (Pi.single j 1)) (Icc lo hi):=
    (continuousOn_finsetSum Finset.univ (fun j _=>dc j)).integrableOn_compact isCompact_Icc
  have h:=MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' (a:=lo) (b:=hi) le
    (chartCurrent a g c) (fun j y=>fderiv ℝ (chartCurrent a g c j) y) ∅ countable_empty hc
    (by
      intro y hy j
      have member:y∈Icc lo hi:=⟨fun i=>(hy.1 i (mem_univ i)).1.le,fun i=>(hy.1 i (mem_univ i)).2.le⟩
      exact ((chart_current_C1 (reg y member).1 G C (reg y member).2 j).differentiableAt (by norm_num)).hasFDerivAt)
    integ
  calc
    _ = ∫y in Icc lo hi,∑j,fderiv ℝ (chartCurrent a g c j) y (Pi.single j 1) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      exact (actual_chart_divergence (reg y hy).1 G C (reg y hy).2).symm
    _ = _ := h
#print axioms actual_box_action_surface
end AdS5CFT4.Moduli.IIB.DualInstanton
