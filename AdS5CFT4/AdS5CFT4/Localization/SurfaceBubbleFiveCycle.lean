import AdS5CFT4.Localization.SurfaceBubbleLocalLimit

/-! Original five-cycle flux primitive of arXiv:0704.1657v3 App.B,
with the orientation chosen so the five-form period is positive.
IIB formula (B.1) is input; the two limiting endpoint readouts and
the actual finite-cutoff fundamental theorem are checked separately. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable def cycleP (z y:ℝ) := y^2*(2*z-1)/(2*z+1)
noncomputable def cycleDensity (z dz y:ℝ) :=
  2*y*(2*z-1)/(2*z+1)+4*y^2*dz/(2*z+1)^2

theorem cycleP_deriv {z:ℝ→ℝ} {dz y:ℝ} (h:HasDerivAt z dz y) (hz:0<2*z y+1) :
    HasDerivAt (fun t:ℝ=>cycleP (z t) t) (cycleDensity (z y) dz y) y := by
  have Y := (hasDerivAt_id y).pow 2
  have D := (h.const_mul 2).add_const 1
  have N := (h.const_mul 2).sub_const 1
  have H := (Y.mul N).div D hz.ne'
  convert H using 1
  · rfl
  · unfold cycleDensity
    simp only [Pi.pow_apply,Pi.mul_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,id_eq]
    field_simp [hz.ne']
    ring

theorem cycleP_bound {z y:ℝ} (hz:(1/2:ℝ)≤z) :
    0≤cycleP z y ∧ cycleP z y≤y^2 := by
  have hpos:0<2*z+1:=by linarith
  unfold cycleP
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hpos.le
  · apply (div_le_iff₀ hpos).2
    nlinarith [sq_nonneg y]

theorem cycle_lower_limit {z:ℝ→ℝ}
    (hz:∀ᶠy:ℝ in nhdsWithin 0 (Ioi 0),(1/2:ℝ)≤z y) :
    Tendsto (fun y:ℝ=>cycleP (z y) y) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have I : Tendsto (fun y:ℝ=>y) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using I.pow 2)
    (hz.mono (fun y h=>(cycleP_bound (y:=y) h).1))
    (hz.mono (fun y h=>(cycleP_bound (y:=y) h).2))

theorem cycle_upper_limit {m:ℕ} (hm:0<m) {a:ℝ} (ha:0<a)
    {b:ℝ→ℝ} {b0:ℝ} (hb:Tendsto b (nhdsWithin 0 (Ioi 0)) (𝓝 b0)) :
    Tendsto (fun r:ℝ=>cycleP (localCluster m a Real.pi b r) (a-r))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (a^2)) := by
  let Z:=localCluster m a Real.pi b
  have Zlim:=cluster_weighted_limit (m:=m) ha Real.pi hb
  change Tendsto (fun r:ℝ=>r*Z r) _ _ at Zlim
  have hm':(0:ℝ)<m:=by exact_mod_cast hm
  have I : Tendsto (fun r:ℝ=>r) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have H:= (((I.const_sub a).pow 2).mul ((Zlim.const_mul 2).sub I)).div
    ((Zlim.const_mul 2).add I) (show 2*((m:ℝ)*a/2)+0≠0 by positivity)
  have E : (a-0)^2*(2*((m:ℝ)*a/2)-0)/(2*((m:ℝ)*a/2)+0)=a^2 := by
    rw [sub_zero,sub_zero,add_zero];field_simp [show 2*((m:ℝ)*a/2)≠0 by positivity]
  rw [E] at H
  apply H.congr'
  exact (sphere_radius_eventually ha).mono (fun r hr=>by
    change (a-r)^2*(2*(r*Z r)-r)/(2*(r*Z r)+r)=(a-r)^2*(2*Z r-1)/(2*Z r+1)
    rw [show 2*(r*Z r)-r=r*(2*Z r-1) by ring,
      show 2*(r*Z r)+r=r*(2*Z r+1) by ring,←mul_left_comm,
      mul_div_mul_left _ _ hr.1.ne'])

noncomputable def finiteFivePeriod (z dz:ℝ→ℝ) (lo hi:ℝ) : ℝ :=
  (1/4:ℝ)*(2*Real.pi)*(2*Real.pi^2)*(∫ y in lo..hi,cycleDensity (z y) (dz y) y)

theorem finiteFivePeriod_exact {z dz:ℝ→ℝ} {lo hi:ℝ}
    (h:∀y∈uIcc lo hi,HasDerivAt z (dz y) y) (hp:∀y∈uIcc lo hi,0<2*z y+1)
    (hI:IntervalIntegrable (fun y=>cycleDensity (z y) (dz y) y) volume lo hi) :
    finiteFivePeriod z dz lo hi=Real.pi^3*(cycleP (z hi) hi-cycleP (z lo) lo) := by
  unfold finiteFivePeriod
  rw [integral_eq_sub_of_hasDerivAt (fun y hy=>cycleP_deriv (h y hy) (hp y hy)) hI]
  ring

#print axioms cycle_lower_limit
#print axioms cycle_upper_limit
#print axioms finiteFivePeriod_exact
end AdS5CFT4.Localization.SurfaceBubble
