import AdS5CFT4.Moduli.SchwingerStaticCalibration
/-! The finite-width connected branch exists uniquely for every
positive probe separation. The comparison slopes in the calibration
are actual regular graphical string branches after the exact radial
change z=Zt, with common neck and independent oriented endpoints. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerStatic
open Real Filter Set MeasureTheory
open AdS5CFT4.Localization.VacuumStripMath
open scoped Topology Interval

theorem tail_at_large_depth {z0:ℝ}(zp:0<z0):
    Tendsto (fun Z:ℝ=>tail (z0/Z)) atTop (𝓝 widthConstant):=by
  have q:Tendsto (fun Z:ℝ=>z0/Z) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).const_mul z0
  have qw:Tendsto (fun Z:ℝ=>z0/Z) atTop (𝓝[Icc (0:ℝ) 1] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨q,?_⟩
    filter_upwards [eventually_ge_atTop z0] with Z hZ;exact ratio_closed zp hZ
  have h:ContinuousWithinAt tail (Icc (0:ℝ) 1) 0:=tail_cont 0 ⟨le_rfl,zero_le_one⟩
  rw [←tail_edges.1]
  exact h.tendsto.comp qw
theorem width_atTop {z0:ℝ}(zp:0<z0):Tendsto (width z0) atTop atTop:=by
  have a:Tendsto (fun Z:ℝ=>2*Z) atTop atTop:=tendsto_id.const_mul_atTop two_pos
  exact a.atTop_mul_pos widthConstant_pos (tail_at_large_depth zp)
theorem width_exists_unique {z0 ell:ℝ}(zp:0<z0)(ep:0<ell):
    ∃!Z:ℝ,z0<Z∧width z0 Z=ell:=by
  obtain ⟨b,hb,hl⟩:=((eventually_gt_atTop z0).and
    ((width_atTop zp).eventually (eventually_gt_atTop ell))).exists
  have cc:ContinuousOn (width z0) (Icc z0 b):=(width_cont zp).mono Icc_subset_Ici_self
  have er:ell∈Icc (width z0 z0) (width z0 b):=⟨by rw [(threshold_zero zp 1 1).1];exact ep.le,hl.le⟩
  obtain ⟨Z,hZ,e⟩:=intermediate_value_Icc hb.le cc er
  have hz:z0<Z:=lt_of_le_of_ne hZ.1 (by intro h;rw [←h,(threshold_zero zp 1 1).1] at e;linarith)
  refine ⟨Z,⟨hz,e⟩,?_⟩
  intro r hr
  apply (width_strict zp).injOn hr.1.le hz.le
  rw [hr.2,e]
theorem measured_graph_endpoints {Z q:ℝ}(hq:q∈Ioo (0:ℝ) 1)
    {X Y p r:ℝ→ℝ}
    (cx:ContinuousOn X (Icc q 1))(cy:ContinuousOn Y (Icc q 1))
    (dx:∀t∈Ioo q 1,HasDerivAt X (p t) t)(dy:∀t∈Ioo q 1,HasDerivAt Y (r t) t)
    (hp:IntervalIntegrable p volume q 1)(hr:IntervalIntegrable r volume q 1):
    graphWidth Z q p r=Z*((X 1-X q)+(Y 1-Y q)):=by
  unfold graphWidth
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.2.le cx dx hp,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.2.le cy dy hr]
def scaledBranch(Z:ℝ)(X:ℝ→ℝ)(z:ℝ):ℝ:=Z*X (z/Z)
theorem graph_scaled_jet {Z z0 z:ℝ}(zp:0<z0)(zz:z0<Z)(hz:z∈Ioo z0 Z)
    {X p:ℝ→ℝ}(d:∀t∈Ioo (z0/Z) 1,HasDerivAt X (p t) t):
    HasDerivAt (scaledBranch Z X) (p (z/Z)) z:=by
  have Zp:=zp.trans zz
  have h:=d (z/Z) ⟨div_lt_div_of_pos_right hz.1 Zp,(div_lt_one Zp).mpr hz.2⟩
  apply ((h.comp z ((hasDerivAt_id' z).div_const Z)).const_mul Z).congr_deriv
  field_simp [Zp.ne']
theorem measured_scaled_branch {Z z0:ℝ}(zp:0<z0)(zz:z0<Z)
    {X p:ℝ→ℝ}(d:∀t∈Ioo (z0/Z) 1,HasDerivAt X (p t) t):
    (∫z in z0..Z,actualStaticArea z (deriv (scaledBranch Z X) z))=
      (∫t in z0/Z..1,bare t (p t))/Z:=by
  have Zp:=zp.trans zz
  have q:=probe_ratio zp zz
  have h:(∫z in z0..Z,actualStaticArea z (deriv (scaledBranch Z X) z))=
      ∫z in z0..Z,areaDensity z (p (z/Z)):=by
    simp only [intervalIntegral.integral_of_le zz.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    change actualStaticArea z (deriv (scaledBranch Z X) z)=areaDensity z (p (z/Z))
    rw [(graph_scaled_jet zp zz hz d).deriv,actual_static_density]
  rw [h]
  have eq:=physicalCut_scaling Zp ⟨zp,zz⟩ p
  unfold physicalCut cutBranch at eq
  have a:(∫t in z0/Z..1,areaDensity t (p t))=∫t in z0/Z..1,bare t (p t):=by
    simp only [intervalIntegral.integral_of_le q.2.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht;exact induced_area (q.1.trans ht.1) _
  rw [a] at eq
  field_simp [zp.ne',Zp.ne'] at eq ⊢
  apply (mul_left_cancel₀ zp.ne')
  linear_combination eq

theorem measured_two_graph_energy {T L Z z0:ℝ}(zp:0<z0)(zz:z0<Z)
    {X Y p r:ℝ→ℝ}(dx:∀t∈Ioo (z0/Z) 1,HasDerivAt X (p t) t)
    (dy:∀t∈Ioo (z0/Z) 1,HasDerivAt Y (r t) t):
    graphEnergy T L Z (z0/Z) p r=T*L^2*(
      (∫z in z0..Z,actualStaticArea z (deriv (scaledBranch Z X) z))+
      (∫z in z0..Z,actualStaticArea z (deriv (scaledBranch Z Y) z))):=by
  rw [measured_scaled_branch zp zz dx,measured_scaled_branch zp zz dy]
  unfold graphEnergy;ring
#print axioms width_exists_unique
#print axioms measured_graph_endpoints
#print axioms measured_two_graph_energy
end AdS5CFT4.Moduli.SchwingerStatic
