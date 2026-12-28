import AdS5CFT4.Moduli.LLMFluxEdgeData
/-! Circular boundary data allowing radius zero, the empty disk.
The two other disk limits have already been proved from the genuine
convolutions on positive-radius disks. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux.Multi
open Real Set Filter
open scoped Topology

theorem zero_disk {r y:ℝ}(hy:0<y):
    diskZ 0 r y=1/2 ∧ diskV 0 r y=0:=by
  have p:0<r^2+y^2:=by positivity
  have d:disc 0 r y=r^2+y^2:=by
    unfold disc B
    simp only [zero_pow (by decide:2≠0),sub_zero,mul_zero,add_zero]
    rw [sqrt_sq p.le]
  rw [diskZ,diskV,d]
  unfold B A
  simp only [zero_pow (by decide:2≠0),sub_zero,add_zero]
  constructor <;>field_simp <;>ring

theorem disk_on_axis {y:ℝ}(hy:0<y)(R:ℝ):diskV R 0 y=0:=by
  have d:disc R 0 y=y^2+R^2:=by
    unfold disc B
    rw [show ((0:ℝ)^2+y^2-R^2)^2+4*y^2*R^2=(y^2+R^2)^2 by ring,sqrt_sq (by positivity)]
  rw [diskV,d]
  simp only [A,zero_pow (by decide:2≠0),zero_add,div_self (by positivity:y^2+R^2≠0),sub_self,zero_div]

theorem disc_positive {y:ℝ}(hy:0<y)(R r:ℝ):0<disc R r y:=(discriminant hy R r).1

theorem disk_smooth_all {R y:ℝ}(hy:0<y):
    ContDiff ℝ 1 (fun r=>diskZ R r y) ∧ ContDiff ℝ 1 (fun r=>diskV R r y) ∧
    Continuous (fun r=>slope R r y):=by
  have d:ContDiff ℝ 1 (fun r=>disc R r y):=by
    unfold disc
    apply ContDiff.sqrt
    · unfold B;fun_prop
    · intro r
      rcases discriminant hy R r with ⟨h,sq⟩
      rw [←sq]
      positivity
  have dn:∀r,disc R r y≠0:=fun r=>(disc_positive hy R r).ne'
  constructor
  · unfold diskZ B
    fun_prop (disch:=exact fun r=>mul_ne_zero two_ne_zero (dn r))
  constructor
  · unfold diskV A
    fun_prop (disch:=assumption)
  · have dc:=d.continuous
    unfold slope dyZ
    fun_prop (disch:=exact fun r=>pow_ne_zero _ (dn r))

theorem height_jet_nonneg {R y:ℝ}(hR:0≤R)(hy:0<y)(r:ℝ):
    HasDerivAt (diskZ R r) (dyZ R r y) y:=by
  rcases hR.eq_or_lt with e|e
  · subst R
    have d:dyZ 0 r y=0:=by simp [dyZ]
    rw [d]
    apply (hasDerivAt_const y (1/2:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with z hz using (zero_disk hz).1
  · exact height_jet e hy r

theorem slope_bound_nonneg {R y:ℝ}(hR:0≤R)(hy:0<y)(r:ℝ):
    |slope R r y|≤1/2:=by
  rcases hR.eq_or_lt with e|e
  · subst R;norm_num [slope,dyZ]
  · exact slope_bound e hy r

theorem range_nonneg {R y:ℝ}(hR:0≤R)(hy:0<y)(r:ℝ):
    |diskZ R r y|≤1/2:=by
  rcases hR.eq_or_lt with e|e
  · subst R
    rw [(zero_disk hy).1,abs_of_pos (by norm_num:0<(1/2:ℝ))]
  · obtain ⟨a,b⟩:=disk_range e hy r
    exact abs_le.mpr ⟨a.le,b.le⟩

theorem zero_disk_limits (r:ℝ):
    Tendsto (diskZ 0 r) (𝓝[>] 0) (𝓝 (1/2)) ∧
    Tendsto (slope 0 r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y=>y*diskV 0 r y) (𝓝[>] 0) (𝓝 0):=by
  refine ⟨?_,?_ ,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (zero_disk hy).1.symm
  · have E:slope 0 r=fun _=>0:=by funext y;norm_num [slope,dyZ]
    rw [E];exact tendsto_const_nhds
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
    rw [(zero_disk hy).2,mul_zero]

/-- The exact strict-color and edge limit of one disk. It includes the
zero disk, which has no actual physical boundary at the origin. -/
def color (R r:ℝ):ℝ:=if R=0 then 1/2 else if r<R then -(1/2) else if r=R then 0 else 1/2

theorem disk_color {R r:ℝ}(hR:0≤R)(hr:0≤r):
    Tendsto (diskZ R r) (𝓝[>] 0) (𝓝 (color R r)):=by
  rcases hR.eq_or_lt with e|e
  · subst R;simpa [color] using (zero_disk_limits r).1
  · by_cases edge:r=R
    · subst r;simpa [color,e.ne',not_lt.mpr (le_refl R)] using (on_edge e).1
    · simpa only [color,e.ne',if_false,edge] using disk_boundary e hr edge

theorem disk_slope_away {R r:ℝ}(hR:0≤R)(hr:0≤r)(off:R=0 ∨ r≠R):
    Tendsto (slope R r) (𝓝[>] 0) (𝓝 0):=by
  rcases hR.eq_or_lt with e|e
  · subst R;exact (zero_disk_limits r).2.1
  · exact (slope_off e hr (off.resolve_left e.ne')).1

theorem disk_V_edge {R r:ℝ}(hR:0≤R)(hr:0≤r):
    Tendsto (fun y=>y*diskV R r y) (𝓝[>] 0) (𝓝 (if r=R then R/2 else 0)):=by
  rcases hR.eq_or_lt with e|e
  · subst R;simpa using (zero_disk_limits r).2.2
  · by_cases edge:r=R
    · subst r;simpa using (on_edge e).2
    · simpa [edge] using (slope_off e hr edge).2

#print axioms zero_disk
#print axioms disk_smooth_all
#print axioms disk_color
#print axioms height_jet_nonneg
end AdS5CFT4.Moduli.LLM.Flux.Multi
