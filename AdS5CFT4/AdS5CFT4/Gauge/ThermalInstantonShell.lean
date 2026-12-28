import AdS5CFT4.Gauge.ThermalInstantonGreen
/-! Genuine positive exterior source at a>H, smeared along
Euclidean time, boundary spatial directions and S5. There is
no singularity at the smooth horizon: the scalar is literally
constant throughout the inner open region. The weak normalized
radial equation is verified against actual continuous derivative
test functions with compact radial support. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalInstanton
open Real Filter Set MeasureTheory
open scoped Topology
def field(gs Q L H a r:ℝ):ℝ:=gs+Q*green L H (max r a)
theorem inner {gs Q L H a r:ℝ}(hr:r≤a):
    field gs Q L H a r=gs+Q*green L H a:=by rw [field,max_eq_right hr]
theorem outer {gs Q L H a r:ℝ}(hr:a≤r):
    field gs Q L H a r=gs+Q*green L H r:=by rw [field,max_eq_left hr]
theorem actual_positive {gs Q L H a:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)(r:ℝ):
    0<field gs Q L H a r:=by
  have R:H<max r a:=lt_of_lt_of_le ha (le_max_right _ _)
  unfold field
  have G:=Green_positive hL hH R
  positivity
theorem inner_jet(gs Q L H a:ℝ){r:ℝ}(hr:r<a):
    HasDerivAt (field gs Q L H a) 0 r:=by
  have E:(fun _:ℝ=>gs+Q*green L H a)=ᶠ[𝓝 r] field gs Q L H a:=by
    filter_upwards [Iio_mem_nhds hr] with u (hu:u<a)
    exact (inner (gs:=gs) (Q:=Q) (L:=L) (H:=H) hu.le).symm
  exact (hasDerivAt_const r (gs+Q*green L H a)).congr_of_eventuallyEq E.symm
theorem outer_jet {gs Q L H a r:ℝ}(hL:0<L)(hH:0<H)(ha:H<a)(hr:a<r):
    HasDerivAt (field gs Q L H a) (-Q/P L H r) r:=by
  have A:=((green_jet hL hH (lt_trans ha hr)).const_mul Q).const_add gs
  have E:Q*(-1/P L H r)=-Q/P L H r:=by ring
  rw [E] at A
  have F:(fun u:ℝ=>gs+Q*green L H u)=ᶠ[𝓝 r] field gs Q L H a:=by
    filter_upwards [Ioi_mem_nhds hr] with u (hu:a<u)
    exact (outer (gs:=gs) (Q:=Q) (L:=L) (H:=H) hu.le).symm
  exact A.congr_of_eventuallyEq F.symm
theorem actual_flux_inner(gs Q L H a:ℝ){r:ℝ}(hr:r<a):
    P L H r*deriv (field gs Q L H a) r=0:=by rw [(inner_jet gs Q L H a hr).deriv,mul_zero]
theorem actual_flux_outer {gs Q L H a r:ℝ}(hL:0<L)(hH:0<H)(ha:H<a)(hr:a<r):
    P L H r*deriv (field gs Q L H a) r= -Q:=by
  rw [(outer_jet hL hH ha hr).deriv]
  field_simp [(P_pos hL hH (lt_trans ha hr)).ne']
theorem actual_continuous {gs Q L H a:ℝ}(hL:0<L)(hH:0<H)(ha:H<a):
    Continuous (field gs Q L H a):=by
  have C:Continuous (fun r:ℝ=>max r a):=continuous_id.max continuous_const
  have G:ContinuousOn (green L H) (Ioi H):=by
    intro r hr
    exact (green_jet hL hH hr).continuousAt.continuousWithinAt
  have D:=G.comp_continuous C (fun r=>lt_of_lt_of_le ha (le_max_right r a))
  exact continuous_const.add (continuous_const.mul D)
theorem actual_regular_horizon {gs Q L H a:ℝ}(ha:H<a):
    HasDerivAt (field gs Q L H a) 0 H:=inner_jet gs Q L H a ha
theorem actual_weak_source {gs Q L H a left right:ℝ}(hL:0<L)(hH:0<H)
    (ha:H<a)(hl:H<left)(hla:left<a)(har:a<right)
    {ψ dψ:ℝ→ℝ}(C:Continuous dψ)(D:∀r:ℝ,HasDerivAt ψ (dψ r) r)
    (boundary:ψ right=0):
    (∫r in left..right,P L H r*deriv (field gs Q L H a) r*dψ r)=Q*ψ a:=by
  let f:ℝ→ℝ:=fun r=>P L H r*deriv (field gs Q L H a) r*dψ r
  have E1:EqOn (fun _=>0:ℝ→ℝ) f (Ioo left a):=by
    intro r hr;unfold f
    rw [actual_flux_inner gs Q L H a hr.2,zero_mul]
  have E2:EqOn (fun r=>-Q*dψ r) f (Ioo a right):=by
    intro r hr;unfold f
    rw [actual_flux_outer hL hH ha hr.1]
  have I1:IntervalIntegrable f volume left a:=
    (intervalIntegrable_const (c:=(0:ℝ))).congr_uIoo (by simpa [uIoo_of_le hla.le] using E1)
  have C2:Continuous (fun r:ℝ=>-Q*dψ r):=continuous_const.mul C
  have I2:IntervalIntegrable f volume a right:=
    (C2.intervalIntegrable _ _).congr_uIoo (by simpa [uIoo_of_le har.le] using E2)
  change (∫r in left..right,f r)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals I1 I2,
    intervalIntegral.integral_congr_Ioo_of_le hla.le E1.symm,
    intervalIntegral.integral_congr_Ioo_of_le har.le E2.symm,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>D r) (C.intervalIntegrable _ _),boundary]
  ring
#print axioms actual_flux_outer
#print axioms actual_continuous
#print axioms actual_weak_source
end AdS5CFT4.Gauge.ThermalInstanton
