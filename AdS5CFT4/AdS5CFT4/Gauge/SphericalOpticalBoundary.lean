import AdS5CFT4.Gauge.SphericalOpticalPath
/-! Recovery of physical equatorial endpoints when r→infinity
and the actual angular position converges. The previous path
bound does not postulate a different boundary distance. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOptical
open Real Filter Set
open scoped Topology InnerProductSpace
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
theorem c_atTop:Tendsto c atTop (𝓝 0):=by
  have H:Tendsto f0 atTop atTop:=by
    unfold f0
    simpa only [add_comm] using (tendsto_atTop_add_const_right atTop (1:ℝ)
      (tendsto_pow_atTop (by decide:2≠0)))
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp H)
theorem s_atTop:Tendsto sinRad atTop (𝓝 1):=by
  have I:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_add 1
  norm_num at I
  have C:=I.sqrt
  have J:=C.inv₀ (by norm_num)
  norm_num at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have H:0<1+r^2:=by positivity
  have Q:0<sqrt (1+r^2):=sqrt_pos.mpr H
  unfold sinRad c f0
  have Z:1+(r^2)⁻¹=(1+r^2)/r^2:=by field_simp [hr.ne'] <;>ring
  rw [Z,sqrt_div H.le,sqrt_sq hr.le]
  field_simp [hr.ne',Q.ne'] <;>ring
theorem actual_equator_limit {α:Type*}{l:Filter α}{r:α→ℝ}{n:α→E}{p:E}(e:E)
    (R:Tendsto r l atTop)(N:Tendsto n l (𝓝 p)):
    Tendsto (fun t=>opt e (n t) (r t)) l (𝓝 p):=by
  have C:=c_atTop.comp R
  have S:=s_atTop.comp R
  have H:=(C.smul (tendsto_const_nhds (x:=e))).add (S.smul N)
  simpa [opt,Function.comp_def] using
    (show Tendsto (fun t=>c (r t) • e+sinRad (r t) • n t) l (𝓝 ((0:ℝ) • e+(1:ℝ) • p)) from H)
/-- A coordinate path approaching either boundary endpoint
indeed has the physical unit equatorial value, when its optical
extension is continuous there. -/
theorem actual_endpoint {μ a b:ℝ}(P:ExteriorPath μ a b E)(ab:a<b){p:E}
    (R:Tendsto P.r (𝓝[>] a) atTop)(N:Tendsto P.n (𝓝[>] a) (𝓝 p)):
    P.Y a=p:=by
  have H:=actual_equator_limit P.pole R N
  have U:Tendsto P.Y (𝓝[>] a) (𝓝 p):=by
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi a),nhdsWithin_le_nhds (Iio_mem_nhds ab)] with t ht ht2
    exact (P.optical t ⟨ht,ht2⟩).symm
  have A:ContinuousWithinAt P.Y (Icc a b) a:=P.contY a ⟨le_rfl,ab.le⟩
  have B:Tendsto P.Y (𝓝[>] a) (𝓝 (P.Y a)):=by
    apply A.tendsto.mono_left
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin (s:=Ioi a),nhdsWithin_le_nhds (Iio_mem_nhds ab)] with t ht ht2
    exact ⟨ht.le,ht2.le⟩
  exact tendsto_nhds_unique B U
theorem actual_final_endpoint {μ a b:ℝ}(P:ExteriorPath μ a b E)(ab:a<b){p:E}
    (R:Tendsto P.r (𝓝[<] b) atTop)(N:Tendsto P.n (𝓝[<] b) (𝓝 p)):
    P.Y b=p:=by
  have H:=actual_equator_limit P.pole R N
  have U:Tendsto P.Y (𝓝[<] b) (𝓝 p):=by
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Iio b),nhdsWithin_le_nhds (Ioi_mem_nhds ab)] with t ht ht2
    exact (P.optical t ⟨ht2,ht⟩).symm
  have A:ContinuousWithinAt P.Y (Icc a b) b:=P.contY b ⟨ab.le,le_rfl⟩
  have B:Tendsto P.Y (𝓝[<] b) (𝓝 (P.Y b)):=by
    apply A.tendsto.mono_left
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin (s:=Iio b),nhdsWithin_le_nhds (Ioi_mem_nhds ab)] with t ht ht2
    exact ⟨ht2.le,ht.le⟩
  exact tendsto_nhds_unique B U
theorem physical_boundary_delay {μ a b L:ℝ}(P:ExteriorPath μ a b E)(ab:a<b)(hμ:0≤μ)(hL:0<L)
    {p q:E}(Ra:Tendsto P.r (𝓝[>] a) atTop)(Na:Tendsto P.n (𝓝[>] a) (𝓝 p))
    (Rb:Tendsto P.r (𝓝[<] b) atTop)(Nb:Tendsto P.n (𝓝[<] b) (𝓝 q)):
    L*arccos ⟪p,q⟫_ℝ≤L*(P.τ b-P.τ a):=by
  have H:=actual_boundary_time P ab hμ
  rw [actual_endpoint P ab Ra Na,actual_final_endpoint P ab Rb Nb] at H
  exact mul_le_mul_of_nonneg_left H hL.le
#print axioms actual_equator_limit
#print axioms physical_boundary_delay
end AdS5CFT4.Gauge.SphericalOptical
