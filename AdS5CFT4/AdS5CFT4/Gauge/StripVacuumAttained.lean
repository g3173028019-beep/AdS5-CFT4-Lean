import AdS5CFT4.Gauge.StripVacuumMinLimit
/-! The minimization class is nonempty and the lower coefficient
is actually attained by the exact physical vacuum strip branches.
Their singular turning derivative is Lebesgue integrable; regularity
requires genuine interior derivatives and continuous endpoint
coordinates, not bounded slope at the turning point. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set Filter MeasureTheory
open scoped Topology Interval
def actualLeg (L s ε:ℝ):StripLeg L s ε where
  X:=fun z=>s*widthConst-physicalX s z
  DX:=fun z=>slope (z/s)
theorem stretch_interval {f:ℝ→ℝ}{s ε:ℝ}(sp:0<s)
    (I:IntervalIntegrable f volume (ε/s) 1):
    IntervalIntegrable (fun z=>f (z/s)) volume ε s:=by
  have J:=I.comp_mul_right (c:=s⁻¹)
  convert J using 1
  all_goals simp [div_eq_mul_inv,sp.ne']
theorem actual_leg_regular {L s ε:ℝ}(lp:0<L)(sp:0<s)(ep:0<ε)(es:ε<s):
    (actualLeg L s ε).Regular:=by
  have M:MapsTo (fun z:ℝ=>z/s) (Icc ε s) (Icc 0 1):=fun z hz=>
    ⟨(div_pos (ep.trans_le hz.1) sp).le,(div_le_one sp).mpr hz.2⟩
  have C:ContinuousOn (fun z:ℝ=>z/s) (Icc ε s):=(continuous_id.div_const s).continuousOn
  have H:ε/s∈Ioo (0:ℝ) 1:=⟨div_pos ep sp,(div_lt_one sp).mpr es⟩
  have I:IntervalIntegrable slope volume (ε/s) 1:=slope_interval.mono_set (by
    rw [uIcc_of_le H.2.le,uIcc_of_le (by norm_num:(0:ℝ)≤1)]
    exact Icc_subset_Icc_left H.1.le)
  refine ⟨continuousOn_const.sub ((tail_cont.comp C M).const_mul s),?_,stretch_interval sp I,?_⟩
  · intro z hz
    have A:=((physical_graph_jet sp (ep.trans hz.1) hz.2).const_sub (s*widthConst))
    simpa [actualLeg] using A
  · have J:= (stretch_interval sp (area_interval H.1 H.2.le)).const_mul (L^3/s^3)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le es.le,integrableOn_Ioc_iff_integrableOn_Ioo] at J ⊢
    apply J.congr_fun _ measurableSet_Ioo
    intro z hz
    change L^3/s^3*areaKernel (z/s)=graphDensity L z (slope (z/s))
    rw [←physical_branch_density lp sp (ep.trans hz.1) hz.2]
    unfold graphDensity curveDensity
    rw [neg_sq]
theorem actual_projected {L s ε:ℝ}(sp:0<s):
    (actualLeg L s ε).projected=s*tail (ε/s):=by
  change (s*widthConst-physicalX s s)-(s*widthConst-physicalX s ε)=_
  rw [(physical_width s).2]
  unfold physicalX
  ring
theorem actual_two_leg_area {L s ε:ℝ}(lp:0<L)(sp:0<s)(ep:0<ε)(es:ε<s):
    (actualLeg L s ε).area+(actualLeg L s ε).area=cutArea L s ε:=by
  unfold StripLeg.area actualLeg
  have E:(∫z in ε..s,graphDensity L z (slope (z/s)))=
      ∫z in ε..s,graphDensity L z (-slope (z/s)):=by
    apply intervalIntegral.integral_congr
    intro z hz
    unfold graphDensity curveDensity
    simp only [neg_sq]
  simp only [E,←two_mul]
  exact actual_cut_area lp sp ep es
theorem attained_width {L s:ℝ}(sp:0<s):
    Tendsto (fun ε=>(actualLeg L s ε).projected+(actualLeg L s ε).projected)
      (𝓝[>] (0:ℝ)) (𝓝 (2*s*widthConst)):=by
  simp_rw [actual_projected sp,←two_mul]
  have A:=(tail_zero.comp (t_to_zero sp)).const_mul (2*s)
  apply A.congr
  intro ε;simp only [Function.comp_apply];ring
theorem attained_area {L w:ℝ}(lp:0<L)(wp:0<w):
    ∀ᶠ ε in 𝓝[>] (0:ℝ),(actualLeg L (turningRadius w) ε).Regular ∧
    ((actualLeg L (turningRadius w) ε).area+(actualLeg L (turningRadius w) ε).area-L^3/ε^2=
      renArea L (turningRadius w) ε):=by
  have sp:=true_radius_pos wp
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds sp)] with ε ep es
  exact ⟨actual_leg_regular lp sp ep es,by rw [actual_two_leg_area lp sp ep es,renArea]⟩
theorem actual_minimizing_limit {L w:ℝ}(lp:0<L)(wp:0<w):
    Tendsto (fun ε=>(actualLeg L (turningRadius w) ε).area+(actualLeg L (turningRadius w) ε).area-L^3/ε^2)
      (𝓝[>] (0:ℝ)) (𝓝 (finiteArea L (turningRadius w))) :=by
  apply (finite_area_limit lp (true_radius_pos wp)).congr'
  filter_upwards [attained_area lp wp] with ε hε
  exact hε.2.symm
#print axioms actual_leg_regular
#print axioms actual_minimizing_limit
end AdS5CFT4.Gauge.StripVacuum
