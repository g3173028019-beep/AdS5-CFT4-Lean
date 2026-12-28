import AdS5CFT4.Localization.SurfaceBubbleFiveCycle
import AdS5CFT4.Localization.SurfaceBubbleFinite

/-! Bind the original five-cycle cutoff period to the actual finite
center geometry on a vertical line that does not cross another source.
Full F5 and fiber topology are external geometry input (App.B). -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real Set Filter Finset MeasureTheory intervalIntegral
open scoped Topology

theorem cont_local_y {c:Center} {x w y:ℝ} (hd:0<disc c.a (radialU c x w) y) :
    ContinuousAt (fun t:ℝ=>localZ c x w t) y := (first_y hd).continuousAt

noncomputable def lineZ {m:ℕ} (c:Fin m→Center) (i:Fin m) (y:ℝ) :=
  totalZ c (c i).x1 (c i).x2 y
noncomputable def lineD {m:ℕ} (c:Fin m→Center) (i:Fin m) (y:ℝ) :=
  ∑j:Fin m,zy (c j).a (radialU (c j) (c i).x1 (c i).x2) y

theorem lineZ_deriv {m:ℕ} (c:Fin m→Center) (i:Fin m) {y:ℝ}
    (hd:∀j,0<disc (c j).a (radialU (c j) (c i).x1 (c i).x2) y) :
    HasDerivAt (lineZ c i) (lineD c i y) y := by
  have H := HasDerivAt.fun_sum (u:=univ) (fun (j:Fin m) _=>(first_y (hd j)))
  exact H.const_add (1/2)

theorem lineD_cont {m:ℕ} (c:Fin m→Center) (i:Fin m) {y:ℝ}
    (hd:∀j,0<disc (c j).a (radialU (c j) (c i).x1 (c i).x2) y) :
    ContinuousAt (lineD c i) y := by
  unfold lineD
  exact continuousAt_finsetSum _ (fun j _=>(zy_deriv (hd j)).continuousAt)

theorem line_near_upper {m:ℕ} (c:Fin m→Center) (i:Fin m) (ha:0<(c i).a)
    (hd:∀j≠i,0<disc (c j).a (radialU (c j) (c i).x1 (c i).x2) (c i).a) :
    Tendsto (fun r:ℝ=>cycleP (lineZ c i ((c i).a-r)) ((c i).a-r))
      (nhdsWithin 0 (Ioi 0)) (𝓝 ((c i).a^2)) := by
  classical
  let bg (r:ℝ):ℝ:=∑j∈(univ:Finset (Fin m)).erase i,localZ (c j) (c i).x1 (c i).x2 ((c i).a-r)
  have C : ContinuousAt bg 0 := by
    unfold bg
    apply continuousAt_finsetSum
    intro j hj
    have D := cont_local_y (hd j (mem_erase.mp hj).1)
    have H : ContinuousAt (fun r:ℝ=>(c i).a-r) 0 := by fun_prop
    apply ContinuousAt.comp ?_ H
    simpa using D
  have hb : Tendsto bg (nhdsWithin 0 (Ioi 0)) (𝓝 (bg 0)) :=
    C.tendsto.mono_left nhdsWithin_le_nhds
  have T := cycle_upper_limit (m:=1) (by decide) ha hb
  apply T.congr'
  exact Eventually.of_forall (fun r=>by
    congr 1
    unfold lineZ totalZ localCluster bg
    rw [←add_assoc,Finset.sum_erase_add _ _ (mem_univ i)]
    simp [sphereU,sphereY,localZ,radialU]
    ring)

theorem line_near_lower {m:ℕ} (c:Fin m→Center) (i:Fin m) (ha:∀j,0<(c j).a) :
    Tendsto (fun r:ℝ=>cycleP (lineZ c i r) r) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have H : ∀ᶠr:ℝ in nhdsWithin 0 (Ioi 0),∀j:Fin m,
      0<disc (c j).a (radialU (c j) (c i).x1 (c i).x2) r := by
    apply eventually_all.mpr
    intro j
    have D : 0<disc (c j).a (radialU (c j) (c i).x1 (c i).x2) 0 := by
      unfold disc bigA radialU;positivity
    exact mem_nhdsWithin_of_mem_nhds ((disc_y_continuous _ _).continuousAt.eventually (lt_mem_nhds D))
  apply cycle_lower_limit
  filter_upwards [H,show ∀ᶠr:ℝ in nhdsWithin 0 (Ioi 0),0<r from self_mem_nhdsWithin] with r hd hr
  exact (total_positive (Fin.pos i) c ha _ _ r hr hd).le

theorem actual_line_period {m:ℕ} (c:Fin m→Center) (i:Fin m) (ha:∀j,0<(c j).a)
    (hd:∀y∈Ioo (0:ℝ) (c i).a,∀j,0<disc (c j).a (radialU (c j) (c i).x1 (c i).x2) y)
    {r:ℝ} (hr:0<r) (rr:2*r<(c i).a) :
    finiteFivePeriod (lineZ c i) (lineD c i) r ((c i).a-r)=
      Real.pi^3*(cycleP (lineZ c i ((c i).a-r)) ((c i).a-r)-cycleP (lineZ c i r) r) := by
  have Hu : ∀y∈uIcc r ((c i).a-r),y∈Ioo (0:ℝ) (c i).a := by
    intro y hy
    rw [uIcc_of_le (by linarith : r≤(c i).a-r)] at hy
    exact ⟨hr.trans_le hy.1,by linarith [hy.2]⟩
  have hp : ∀y∈uIcc r ((c i).a-r),0<2*lineZ c i y+1 := by
    intro y hy
    have Z:=total_positive (Fin.pos i) c ha _ _ y (Hu y hy).1 (hd y (Hu y hy))
    unfold lineZ
    linarith
  have C : ContinuousOn (fun y=>cycleDensity (lineZ c i y) (lineD c i y) y) (uIcc r ((c i).a-r)) := by
    intro y hy
    have A := (lineZ_deriv c i (hd y (Hu y hy))).continuousAt.continuousWithinAt
    have B := (lineD_cont c i (hd y (Hu y hy))).continuousWithinAt
    unfold cycleDensity
    fun_prop
  exact finiteFivePeriod_exact (fun y hy=>lineZ_deriv c i (hd y (Hu y hy))) hp
    (C.intervalIntegrable)

theorem actual_line_flux_limit {m:ℕ} (c:Fin m→Center) (i:Fin m) (ha:∀j,0<(c j).a)
    (hd:∀y∈Ioo (0:ℝ) (c i).a,∀j,0<disc (c j).a (radialU (c j) (c i).x1 (c i).x2) y)
    (hsep:∀j≠i,0<disc (c j).a (radialU (c j) (c i).x1 (c i).x2) (c i).a) :
    Tendsto (fun r:ℝ=>finiteFivePeriod (lineZ c i) (lineD c i) r ((c i).a-r))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.pi^3*(c i).a^2)) := by
  have T := ((line_near_upper c i (ha i) hsep).sub (line_near_lower c i ha)).const_mul (Real.pi^3)
  simp only [sub_zero] at T
  apply T.congr'
  exact ((sphere_radius_eventually (show 0<(c i).a/2 by positivity))).mono (fun r hr=>
    (actual_line_period c i ha hd hr.1 (by linarith [hr.2])).symm)

#print axioms actual_line_flux_limit
end AdS5CFT4.Localization.SurfaceBubble
