import AdS5CFT4.Localization.SurfaceBubbleLocalLimit

/-! Actual leading orbit-metric coefficients of (3.1) at a point
source, in a fixed direction, allowing coincident multiplicity.
Global smoothness is not inferred from a pointwise leading metric. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real Filter Set
open scoped Topology

noncomputable def baseWarp (z y:ℝ) := Real.sqrt (4*z^2-1)/(2*y)
noncomputable def fiberWarp (z y:ℝ) := 2*y/Real.sqrt (4*z^2-1)
noncomputable def adsWarp (z y:ℝ) := y*Real.sqrt ((2*z+1)/(2*z-1))
noncomputable def sphereWarp (z y:ℝ) := y*Real.sqrt ((2*z-1)/(2*z+1))

theorem weighted_base_eq {r z y:ℝ} (hr:0<r) :
    r*baseWarp z y=Real.sqrt (4*(r*z)^2-r^2)/(2*y) := by
  unfold baseWarp
  rw [show 4*(r*z)^2-r^2=r^2*(4*z^2-1) by ring,
    Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]
  ring

theorem cluster_orbit_limits {m:ℕ} (hm:0<m) {a:ℝ} (ha:0<a) (θ:ℝ)
    {b:ℝ→ℝ} {b0:ℝ} (hb:Tendsto b (nhdsWithin 0 (Ioi 0)) (𝓝 b0)) :
    Tendsto (fun r:ℝ=>r*baseWarp (localCluster m a θ b r) (sphereY a r θ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 ((m:ℝ)/2)) ∧
    Tendsto (fun r:ℝ=>fiberWarp (localCluster m a θ b r) (sphereY a r θ)/r)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (2/(m:ℝ))) ∧
    Tendsto (fun r:ℝ=>adsWarp (localCluster m a θ b r) (sphereY a r θ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 a) ∧
    Tendsto (fun r:ℝ=>sphereWarp (localCluster m a θ b r) (sphereY a r θ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 a) := by
  let Z := localCluster m a θ b
  have Zlim := cluster_weighted_limit (m:=m) ha θ hb
  change Tendsto (fun r:ℝ=>r*Z r) _ _ at Zlim
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have I : Tendsto (fun r:ℝ=>r) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have Y : Tendsto (fun r:ℝ=>sphereY a r θ) (nhdsWithin 0 (Ioi 0)) (𝓝 a) := by
    simpa [sphereY] using (I.mul_const (Real.cos θ)).const_add a
  have A := (((Zlim.pow 2).const_mul 4).sub (I.pow 2)).sqrt
  have B := A.div (Y.const_mul 2) (show 2*a≠0 by positivity)
  have E : Real.sqrt (4*((m:ℝ)*a/2)^2-0^2)/(2*a)=(m:ℝ)/2 := by
    rw [show 4*((m:ℝ)*a/2)^2-0^2=((m:ℝ)*a)^2 by ring,Real.sqrt_sq (by positivity)]
    field_simp [ha.ne']
  rw [E] at B
  have Base : Tendsto (fun r:ℝ=>r*baseWarp (Z r) (sphereY a r θ)) _ _ :=
    B.congr' ((sphere_radius_eventually ha).mono (fun r hr=>(weighted_base_eq hr.1).symm))
  refine ⟨Base,?_,?_,?_⟩
  · have V := Base.inv₀ (show (m:ℝ)/2≠0 by positivity)
    rw [show ((m:ℝ)/2)⁻¹=2/(m:ℝ) by ring] at V
    apply V.congr'
    exact Eventually.of_forall (fun r=>by
      change (r*(Real.sqrt (4*(Z r)^2-1)/(2*sphereY a r θ)))⁻¹=
        (2*sphereY a r θ/Real.sqrt (4*(Z r)^2-1))/r
      rw [mul_inv_rev,inv_div]
      ring)
  · have J:= ((Zlim.const_mul 2).add I).div ((Zlim.const_mul 2).sub I)
      (show 2*((m:ℝ)*a/2)-0≠0 by rw [sub_zero];positivity)
    have H := Y.mul J.sqrt
    have E1 : a*Real.sqrt ((2*((m:ℝ)*a/2)+0)/(2*((m:ℝ)*a/2)-0))=a := by
      rw [add_zero,sub_zero,div_self (by positivity),Real.sqrt_one,mul_one]
    rw [E1] at H
    apply H.congr'
    exact (sphere_radius_eventually ha).mono (fun r hr=>by
      change sphereY a r θ*Real.sqrt ((2*(r*Z r)+r)/(2*(r*Z r)-r)) =
        sphereY a r θ*Real.sqrt ((2*Z r+1)/(2*Z r-1))
      rw [show 2*(r*Z r)+r=r*(2*Z r+1) by ring,show 2*(r*Z r)-r=r*(2*Z r-1) by ring,
        mul_div_mul_left _ _ hr.1.ne'])
  · have J:= ((Zlim.const_mul 2).sub I).div ((Zlim.const_mul 2).add I)
      (show 2*((m:ℝ)*a/2)+0≠0 by positivity)
    have H := Y.mul J.sqrt
    have E1 : a*Real.sqrt ((2*((m:ℝ)*a/2)-0)/(2*((m:ℝ)*a/2)+0))=a := by
      rw [add_zero,sub_zero,div_self (by positivity),Real.sqrt_one,mul_one]
    rw [E1] at H
    apply H.congr'
    exact (sphere_radius_eventually ha).mono (fun r hr=>by
      change sphereY a r θ*Real.sqrt ((2*(r*Z r)-r)/(2*(r*Z r)+r)) =
        sphereY a r θ*Real.sqrt ((2*Z r-1)/(2*Z r+1))
      rw [show 2*(r*Z r)+r=r*(2*Z r+1) by ring,show 2*(r*Z r)-r=r*(2*Z r-1) by ring,
        mul_div_mul_left _ _ hr.1.ne'])

#print axioms cluster_orbit_limits
end AdS5CFT4.Localization.SurfaceBubble
