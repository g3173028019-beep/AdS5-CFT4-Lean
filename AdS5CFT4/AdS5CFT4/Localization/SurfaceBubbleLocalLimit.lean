import AdS5CFT4.Localization.SurfaceBubbleSphere
import Mathlib.Topology.Order.Basic

/-! True fixed-direction near-center limits of the master function,
including coincident-source multiplicity and a regular background.
Only the classical orbit-metric branch is addressed here. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real Filter Set
open scoped Topology

theorem sphereS_at_zero {a:ℝ} (ha:0<a) (θ:ℝ) :
    sphereS a 0 θ=2*a := by
  unfold sphereS
  rw [show (0:ℝ)^2+4*a^2+4*a*0*Real.cos θ=(2*a)^2 by ring,Real.sqrt_sq (by positivity)]

theorem sphereS_cont_r (a θ:ℝ) : Continuous (fun r:ℝ=>sphereS a r θ) := by
  unfold sphereS;fun_prop

theorem sphereS_limit {a:ℝ} (ha:0<a) (θ:ℝ) :
    Tendsto (fun r:ℝ=>sphereS a r θ) (nhdsWithin 0 (Ioi 0)) (𝓝 (2*a)) := by
  rw [←sphereS_at_zero ha θ]
  exact (sphereS_cont_r a θ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem sphere_radius_eventually {a:ℝ} (ha:0<a) :
    ∀ᶠr:ℝ in nhdsWithin 0 (Ioi 0),0<r ∧ r<a := by
  have h1 : ∀ᶠr:ℝ in nhdsWithin 0 (Ioi 0),0<r := self_mem_nhdsWithin
  exact h1.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha))

theorem weighted_source_eq {a r:ℝ} (hr:0<r) (h:r<a) (θ:ℝ) :
    r*source a (sphereU r θ) (sphereY a r θ)=
      bigA a (sphereU r θ) (sphereY a r θ)/(2*sphereS a r θ)-r/2 := by
  unfold source
  rw [sphere_root hr h θ]
  field_simp [ne_of_gt hr,ne_of_gt (sphere_s_pos hr h θ)]

theorem weighted_source_limit {a:ℝ} (ha:0<a) (θ:ℝ) :
    Tendsto (fun r:ℝ=>r*source a (sphereU r θ) (sphereY a r θ))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (a/2)) := by
  have C : Continuous (fun r:ℝ=>bigA a (sphereU r θ) (sphereY a r θ)) := by
    unfold bigA sphereU sphereY;fun_prop
  have H : Tendsto (fun r:ℝ=>bigA a (sphereU r θ) (sphereY a r θ)) (nhdsWithin 0 (Ioi 0))
      (𝓝 (bigA a (sphereU 0 θ) (sphereY a 0 θ))) :=
    C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have E : bigA a (sphereU 0 θ) (sphereY a 0 θ)=2*a^2 := by
    unfold bigA sphereU sphereY;ring
  rw [E] at H
  have S := sphereS_limit ha θ
  have hi : Tendsto (fun r:ℝ=>r) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have T := (H.div (S.const_mul 2) (show 2*(2*a)≠0 by positivity)).sub
    (hi.div_const 2)
  have V : 2*a^2/(2*(2*a))-0/2=a/2 := by field_simp [ha.ne'];ring
  rw [V] at T
  exact T.congr' ((sphere_radius_eventually ha).mono (fun r hr=>(weighted_source_eq hr.1 hr.2 θ).symm))

theorem sphereConn_limit {a:ℝ} (ha:0<a) (θ:ℝ) :
    Tendsto (sphereConn a · θ) (nhdsWithin 0 (Ioi 0)) (𝓝 ((Real.cos θ-1)/2)) := by
  have I : Tendsto (fun r:ℝ=>r) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have X := ((I.add_const (2*a*Real.cos θ)).div ((sphereS_limit ha θ).const_mul 2)
    (show 2*(2*a)≠0 by positivity)).sub_const (1/2)
  have H : (0+2*a*Real.cos θ)/(2*(2*a))-1/2=(Real.cos θ-1)/2 := by
    field_simp [ha.ne'];ring
  rw [H] at X
  exact X

noncomputable def localCluster (m:ℕ) (a θ:ℝ) (background:ℝ→ℝ) (r:ℝ) : ℝ :=
  1/2+(m:ℝ)*source a (sphereU r θ) (sphereY a r θ)+background r

theorem cluster_weighted_limit {m:ℕ} {a:ℝ} (ha:0<a) (θ:ℝ)
    {b:ℝ→ℝ} {b0:ℝ} (hb:Tendsto b (nhdsWithin 0 (Ioi 0)) (𝓝 b0)) :
    Tendsto (fun r:ℝ=>r*localCluster m a θ b r) (nhdsWithin 0 (Ioi 0)) (𝓝 ((m:ℝ)*a/2)) := by
  have I : Tendsto (fun r:ℝ=>r) (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have H := ((I.div_const 2).add ((weighted_source_limit ha θ).const_mul (m:ℝ))).add (I.mul hb)
  have E : (0:ℝ)/2+(m:ℝ)*(a/2)+0*b0=(m:ℝ)*a/2 := by ring
  rw [E] at H
  apply H.congr'
  exact Eventually.of_forall (fun r=>by unfold localCluster;ring)

#print axioms weighted_source_limit
#print axioms sphereConn_limit
#print axioms cluster_weighted_limit
end AdS5CFT4.Localization.SurfaceBubble
