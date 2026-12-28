import AdS5CFT4.Localization.WilsonNearestFiniteRoot
import AdS5CFT4.Localization.WilsonPlanarCompact
import AdS5CFT4.Localization.WilsonBesselFirstRoot
/-! The actual finite-rank logarithmic Wilson weak-coupling
radius tends to the planar Bessel first-zero distance. Lower bound:
uniform convergence and positivity below the planar first zero.
Upper bound: genuine sign change of the finite polynomial and IVT.
No need to exchange zero limits with an unproved formal expansion. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

theorem radius_lower{a:ℝ}(A:0<a)(H:a<firstRoot):
    ∀ᶠ n:ℕ in atTop,a < radiusU n:=by
  have B:0<besselRatio (-a):=first_root_below A.le H
  have T: TendstoUniformlyOn scaledPolynomial besselRatio atTop (Icc (-a) 0):=
    signed_compact isCompact_Icc
  have U:=(tendsto_add_atTop_nat 1).eventually
    ((Metric.tendstoUniformlyOn_iff.mp T) (besselRatio (-a)/2) (by positivity))
  filter_upwards [eventually_gt_atTop (0:ℕ),U] with n N E
  by_contra! Q
  have R:=radiusU_pos n N
  have X:-radiusU n∈Icc (-a) (0:ℝ):=⟨by linarith,by linarith⟩
  have J:=E (-radiusU n) X
  change dist (besselRatio (-radiusU n)) (scaledPolynomial (n+1) (-radiusU n))<besselRatio (-a)/2 at J
  rw [radiusU_actual_root n N,Real.dist_eq,sub_zero] at J
  have L:besselRatio (-a)≤besselRatio (-radiusU n):=
    first_band_strict.antitoneOn
      (show radiusU n∈Icc (0:ℝ) 4 from ⟨R.le,Q.trans (H.trans first_root_spec.2.1).le⟩)
      (show a∈Icc (0:ℝ) 4 from ⟨A.le,(H.trans first_root_spec.2.1).le⟩) Q
  rw [abs_of_pos (B.trans_le L)] at J
  linarith

theorem radius_upper{b:ℝ}(H:firstRoot<b)(B:b<4):
    ∀ᶠ n:ℕ in atTop,radiusU n ≤ b:=by
  have E:=signed_moving (N:=fun n:ℕ=>n+1) (u:=fun _=> -b) (tendsto_add_atTop_nat 1)
    (tendsto_const_nhds : Tendsto (fun _ :ℕ=> -b) atTop (𝓝 (-b)))
  have J:besselRatio (-b)<0:=first_root_above H B.le
  filter_upwards [E.eventually (gt_mem_nhds J),eventually_gt_atTop (0:ℕ)] with n G N
  change scaledPolynomial (n+1) (-b)<0 at G
  have C:ContinuousOn (fun u:ℝ=>scaledPolynomial (n+1) (-u)) (Icc 0 b):=by
    apply Continuous.continuousOn
    unfold scaledPolynomial associatedAtNeg
    fun_prop
  obtain ⟨v,V,Z⟩:=intermediate_value_Icc' (show 0≤b from (first_root_spec.1.trans H).le) C
    (show (0:ℝ)∈Icc (scaledPolynomial (n+1) (-b)) (scaledPolynomial (n+1) (-0)) from
      ⟨G.le,by simp [scaled_zero]⟩)
  exact (radiusU_min n N Z).trans V.2

theorem physical_planar_radius:Tendsto radiusU atTop (𝓝 firstRoot):=by
  rw [tendsto_order]
  constructor
  · intro a A
    let c:ℝ:=(max a 0+firstRoot)/2
    have L:max a 0<firstRoot:=max_lt A first_root_spec.1
    have c0:0<c:=by unfold c;linarith [le_max_right a 0,first_root_spec.1]
    have C:c<firstRoot:=by unfold c;linarith
    have D:a<c:=by unfold c;linarith [le_max_left a 0]
    exact (radius_lower c0 C).mono fun _ H=>D.trans H
  · intro b B
    let c:ℝ:=(min b 4+firstRoot)/2
    have L:firstRoot < min b 4:=lt_min B first_root_spec.2.1
    have c0:firstRoot<c:=by unfold c;linarith
    have C:c<4:=by unfold c;linarith [min_le_right b 4,first_root_spec.2.1]
    have D:c<b:=by unfold c;linarith [min_le_left b 4]
    exact (radius_upper c0 C).mono fun _ H=>H.trans_lt D

theorem physical_coupling_radius_limit:
    Tendsto (fun n:ℕ=>sPole n (minRoot n)) atTop (𝓝 (4*firstRoot)):=by
  apply (physical_planar_radius.const_mul 4).congr
  intro n
  unfold radiusU
  ring

#print axioms physical_planar_radius
#print axioms physical_coupling_radius_limit
end AdS5CFT4.Localization.WilsonZeros
