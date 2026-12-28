import AdS5CFT4.Localization.DiskPairFarLimit
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Actual radial Hessian-flux regularity for fixed noncoincident second disk
The first disk's radial coordinate z reaches both the conformal boundary
and the smooth polar cap. At the cap the chart derivative of its radius
diverges, but the intrinsic area-weighted inverse metric (R²−z²)/R
cancels it. For the literal BF closed Green with d>0, all denominators
are bounded away from zero; rationalizing the radial derivative gives
a continuously extended flux vanishing at both endpoints. The result
uses an independent second bulk point, not a far-field approximation.
-/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DiskPairFlux
open DiskPairKernel DiskPairFarLimit
def angleDot(T r φ ψ:ℝ):ℝ:=radius T r*(cos φ*cos ψ+sin φ*sin ψ)
def chordE(R T z r φ ψ d:ℝ):ℝ:=d^2+R^2+T^2-2*radius R z*angleDot T r φ ψ
def chordD(R T z r φ ψ d:ℝ):ℝ:=(chordE R T z r φ ψ d)^2-4*z^2*r^2
theorem chord_eq {R T z r φ ψ d:ℝ}(R0:0<R)(T0:0<T)(Z:z∈Icc (0:ℝ) R)(U:r∈Icc (0:ℝ) T):
    chordE R T z r φ ψ d=rawE R T z r φ ψ d:=by
  have A:(radius R z)^2=R^2-z^2:=by
    unfold radius;rw [sq_sqrt];nlinarith [mul_nonneg (sub_nonneg.mpr Z.2) (add_nonneg R0.le Z.1)]
  have B:(radius T r)^2=T^2-r^2:=by
    unfold radius;rw [sq_sqrt];nlinarith [mul_nonneg (sub_nonneg.mpr U.2) (add_nonneg T0.le U.1)]
  unfold chordE angleDot rawE F planeSq x y
  linear_combination -(radius R z)^2*(sin_sq_add_cos_sq φ)-(radius T r)^2*(sin_sq_add_cos_sq ψ)-A-B
theorem chord_pos {R T z r φ ψ d:ℝ}(R0:0<R)(T0:0<T)(Z:z∈Icc (0:ℝ) R)(U:r∈Icc (0:ℝ) T)(D:0<d):
    0<chordD R T z r φ ψ d:=by
  rw [chordD,chord_eq R0 T0 Z U]
  have K:0≤planeSq R T z r φ ψ:=by unfold planeSq;positivity
  have A:0<rawE R T z r φ ψ d-2*z*r:=by unfold rawE F;nlinarith [sq_pos_of_pos D,sq_nonneg (z-r)]
  have B:0<rawE R T z r φ ψ d+2*z*r:=by unfold rawE F;nlinarith [sq_pos_of_pos D,sq_nonneg (z+r)]
  nlinarith only [mul_pos A B]
def chordGreen(R T z r φ ψ d:ℝ):ℝ:=
    r^2/(2*π^2)*z^2*chordE R T z r φ ψ d/(chordD R T z r φ ψ d*sqrt (chordD R T z r φ ψ d))
theorem chord_green_eq {R T z r φ ψ d:ℝ}(R0:0<R)(T0:0<T)(Z:z∈Icc (0:ℝ) R)(U:r∈Icc (0:ℝ) T):
    chordGreen R T z r φ ψ d=rawGreen R T z r φ ψ d:=by
  unfold chordGreen chordD rawGreen rawD
  rw [chord_eq R0 T0 Z U]
  rw [show ((2:ℝ)*z*r)^2=4*z^2*r^2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring
theorem radius_D {R z:ℝ}(R0:0<R)(Z:z∈Ioo (0:ℝ) R):
    HasDerivAt (radius R) (-z/radius R z) z:=by
  have H:0<R^2-z^2:=by nlinarith [mul_pos (sub_pos.mpr Z.2) (add_pos R0 Z.1)]
  apply (((hasDerivAt_pow 2 z).const_sub (R^2)).sqrt H.ne').congr_deriv
  unfold radius
  field_simp [(sqrt_pos.2 H).ne'] <;>ring
def chordEVel(R T z r φ ψ d:ℝ):ℝ:=2*z*angleDot T r φ ψ/radius R z
def chordDVel(R T z r φ ψ d:ℝ):ℝ:=2*chordE R T z r φ ψ d*chordEVel R T z r φ ψ d-8*z*r^2
theorem chordE_D {R T z r φ ψ d:ℝ}(R0:0<R)(Z:z∈Ioo (0:ℝ) R):
    HasDerivAt (fun z ↦chordE R T z r φ ψ d) (chordEVel R T z r φ ψ d) z:=by
  have H:=(((radius_D R0 Z).const_mul 2).mul_const (angleDot T r φ ψ)).const_sub (d^2+R^2+T^2)
  apply H.congr_deriv
  unfold chordEVel;ring
theorem chordD_D {R T z r φ ψ d:ℝ}(R0:0<R)(Z:z∈Ioo (0:ℝ) R):
    HasDerivAt (fun z ↦chordD R T z r φ ψ d) (chordDVel R T z r φ ψ d) z:=by
  have H:=((chordE_D R0 (T:=T) (r:=r) (φ:=φ) (ψ:=ψ) (d:=d) Z).pow 2).sub
    (((hasDerivAt_pow 2 z).const_mul 4).mul_const (r^2))
  apply H.congr_deriv
  unfold chordDVel;ring
def weightedEVel(R T z r φ ψ d:ℝ):ℝ:=2*z*radius R z*angleDot T r φ ψ
def weightedDVel(R T z r φ ψ d:ℝ):ℝ:=
    2*chordE R T z r φ ψ d*weightedEVel R T z r φ ψ d-8*z*r^2*(R^2-z^2)
theorem radial_weighted {R T z r φ ψ d:ℝ}(R0:0<R)(Z:z∈Ioo (0:ℝ) R):
    (R^2-z^2)*chordEVel R T z r φ ψ d=weightedEVel R T z r φ ψ d ∧
    (R^2-z^2)*chordDVel R T z r φ ψ d=weightedDVel R T z r φ ψ d:=by
  have P:0<radius R z:=sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.mpr Z.2) (add_pos R0 Z.1)])
  have Q:=radius_sq R0 Z
  have H:(R^2-z^2)*chordEVel R T z r φ ψ d=weightedEVel R T z r φ ψ d:=by
    unfold chordEVel weightedEVel
    rw [←Q];field_simp [P.ne'] <;>ring
  refine ⟨H,?_⟩
  unfold chordDVel weightedDVel
  linear_combination 2*chordE R T z r φ ψ d*H
-- The true flux equals the following regular function on the closed interval.
def regularFlux(R T z r φ ψ d:ℝ):ℝ:=
  let E:=chordE R T z r φ ψ d
  let D:=chordD R T z r φ ψ d
  r^2/(2*π^2*R)*((2*z*(R^2-z^2)*E+z^2*weightedEVel R T z r φ ψ d)/(D*sqrt D)
    -(3/2:ℝ)*z^2*E*weightedDVel R T z r φ ψ d/(D^2*sqrt D))
theorem flux_cont {R T r φ ψ d:ℝ}(R0:0<R)(T0:0<T)(U:r∈Icc (0:ℝ) T)(D:0<d):
    ContinuousOn (fun z ↦regularFlux R T z r φ ψ d) (Icc (0:ℝ) R):=by
  intro z Z
  have H:=chord_pos (φ:=φ) (ψ:=ψ) R0 T0 Z U D
  have C1:ContinuousAt (fun u ↦chordD R T u r φ ψ d) z:=by
    unfold chordD chordE radius angleDot;fun_prop
  have C2:ContinuousAt (fun u ↦2*u*(R^2-u^2)*chordE R T u r φ ψ d+
      u^2*weightedEVel R T u r φ ψ d) z:=by unfold weightedEVel chordE radius angleDot;fun_prop
  have C3:ContinuousAt (fun u ↦(3/2:ℝ)*u^2*chordE R T u r φ ψ d*weightedDVel R T u r φ ψ d) z:=by
    unfold weightedDVel weightedEVel chordE radius angleDot;fun_prop
  have CS:ContinuousAt (fun u ↦sqrt (chordD R T u r φ ψ d)) z:=
    continuous_sqrt.continuousAt.comp C1
  have A:=C2.div (C1.mul CS) (mul_ne_zero H.ne' (sqrt_pos.2 H).ne')
  have Q:(chordD R T z r φ ψ d)^2≠0:=pow_ne_zero 2 H.ne'
  have B:=C3.div ((C1.pow 2).mul CS) (mul_ne_zero Q (sqrt_pos.2 H).ne')
  exact ((A.sub B).const_mul (r^2/(2*π^2*R))).continuousWithinAt
theorem flux_zero {R T r φ ψ d:ℝ}(R0:0<R):
    regularFlux R T 0 r φ ψ d=0 ∧ regularFlux R T R r φ ψ d=0:=by
  constructor
  · simp [regularFlux]
  · simp [regularFlux,weightedDVel,weightedEVel,radius]
def greenVel(R T z r φ ψ d:ℝ):ℝ:=
  let E:=chordE R T z r φ ψ d
  let D:=chordD R T z r φ ψ d
  r^2/(2*π^2)*((2*z*E+z^2*chordEVel R T z r φ ψ d)/(D*sqrt D)
    -(3/2:ℝ)*z^2*E*chordDVel R T z r φ ψ d/(D^2*sqrt D))
theorem green_D {R T z r φ ψ d:ℝ}(R0:0<R)(T0:0<T)(Z:z∈Ioo (0:ℝ) R)(U:r∈Icc (0:ℝ) T)(D0:0<d):
    HasDerivAt (fun z ↦rawGreen R T z r φ ψ d) (greenVel R T z r φ ψ d) z:=by
  let E:=chordE R T z r φ ψ d
  let D:=chordD R T z r φ ψ d
  have P:0<D:=chord_pos R0 T0 (Ioo_subset_Icc_self Z) U D0
  have N:=(((hasDerivAt_pow 2 z).const_mul (r^2/(2*π^2))).mul
    (chordE_D (T:=T) (r:=r) (φ:=φ) (ψ:=ψ) (d:=d) R0 Z))
  have F:=chordD_D (T:=T) (r:=r) (φ:=φ) (ψ:=ψ) (d:=d) R0 Z
  have J:=N.div (F.mul (F.sqrt P.ne')) (mul_ne_zero P.ne' (sqrt_pos.2 P).ne')
  have G:HasDerivAt (fun z ↦chordGreen R T z r φ ψ d) (greenVel R T z r φ ψ d) z:=by
    apply J.congr_deriv
    unfold greenVel
    change _=r^2/(2*π^2)*((2*z*E+z^2*chordEVel R T z r φ ψ d)/(D*sqrt D)
      -(3/2:ℝ)*z^2*E*chordDVel R T z r φ ψ d/(D^2*sqrt D))
    norm_num only [Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    change (((r^2/(2*π^2)*(2*z))*E+(r^2/(2*π^2)*z^2)*chordEVel R T z r φ ψ d)*(D*sqrt D)-
      r^2/(2*π^2)*z^2*E*(chordDVel R T z r φ ψ d*sqrt D+D*(chordDVel R T z r φ ψ d/(2*sqrt D))))/(D*sqrt D)^2=_
    field_simp [pi_ne_zero,P.ne',(sqrt_pos.2 P).ne']
    ring_nf
    try rw [sq_sqrt P.le]
    ring
  apply G.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds Z.1 Z.2] with u V
  exact (chord_green_eq R0 T0 (Ioo_subset_Icc_self V) U).symm
def actualFlux(R T z r φ ψ d:ℝ):ℝ:=(R^2-z^2)/R*deriv (fun z ↦rawGreen R T z r φ ψ d) z
theorem actual_flux_eq {R T z r φ ψ d:ℝ}(R0:0<R)(T0:0<T)(Z:z∈Ioo (0:ℝ) R)(U:r∈Icc (0:ℝ) T)(D0:0<d):
    actualFlux R T z r φ ψ d=regularFlux R T z r φ ψ d:=by
  rw [actualFlux,(green_D R0 T0 Z U D0).deriv]
  obtain ⟨A,B⟩:=radial_weighted (T:=T) (r:=r) (φ:=φ) (ψ:=ψ) (d:=d) R0 Z
  unfold greenVel regularFlux
  rw [←A,←B]
  ring
theorem actual_flux_UV {R T r φ ψ d:ℝ}(R0:0<R)(T0:0<T)(U:r∈Icc (0:ℝ) T)(D0:0<d):
    Tendsto (fun z ↦actualFlux R T z r φ ψ d) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:∀ᶠz:ℝ in 𝓝[>] 0,z∈Ioo 0 R:=by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds R0).filter_mono nhdsWithin_le_nhds] with z A B using ⟨A,B⟩
  have C:𝓝[>] (0:ℝ)≤𝓝[Icc 0 R] 0:=nhdsWithin_le_iff.mpr (H.mono (fun _ V ↦Ioo_subset_Icc_self V))
  have L:=((flux_cont (φ:=φ) (ψ:=ψ) R0 T0 U D0) 0 ⟨le_rfl,R0.le⟩).tendsto.mono_left C
  rw [(flux_zero (T:=T) (r:=r) (φ:=φ) (ψ:=ψ) (d:=d) R0).1] at L
  apply L.congr'
  filter_upwards [H] with z Z
  exact (actual_flux_eq R0 T0 Z U D0).symm
theorem actual_flux_cap {R T r φ ψ d:ℝ}(R0:0<R)(T0:0<T)(U:r∈Icc (0:ℝ) T)(D0:0<d):
    Tendsto (fun z ↦actualFlux R T z r φ ψ d) (𝓝[<] R) (𝓝 0):=by
  have H:∀ᶠz:ℝ in 𝓝[<] R,z∈Ioo 0 R:=by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds R0).filter_mono nhdsWithin_le_nhds] with z A B using ⟨B,A⟩
  have C:𝓝[<] R≤𝓝[Icc 0 R] R:=nhdsWithin_le_iff.mpr (H.mono (fun _ V ↦Ioo_subset_Icc_self V))
  have L:=((flux_cont (φ:=φ) (ψ:=ψ) R0 T0 U D0) R ⟨R0.le,le_rfl⟩).tendsto.mono_left C
  rw [(flux_zero (T:=T) (r:=r) (φ:=φ) (ψ:=ψ) (d:=d) R0).2] at L
  apply L.congr'
  filter_upwards [H] with z Z
  exact (actual_flux_eq R0 T0 Z U D0).symm
theorem angle_periodic(R T z r ψ d:ℝ):Function.Periodic (fun φ ↦rawGreen R T z r φ ψ d) (2*π):=by
  intro φ
  unfold rawGreen rawD rawE F planeSq x y
  simp only [cos_add_two_pi,sin_add_two_pi]
def angularFlux(R T z r φ ψ d:ℝ):ℝ:=
    R/(R^2-z^2)*deriv (fun φ ↦rawGreen R T z r φ ψ d) φ
theorem angular_flux_periodic(R T z r ψ d:ℝ):Function.Periodic (fun φ ↦angularFlux R T z r φ ψ d) (2*π):=by
  intro φ
  have E:(fun a ↦rawGreen R T z r (a+2*π) ψ d)=(fun a ↦rawGreen R T z r a ψ d):=
    funext (angle_periodic R T z r ψ d)
  have H:=deriv_comp_add_const (fun a ↦rawGreen R T z r a ψ d) (2*π) φ
  rw [E] at H
  change R/(R^2-z^2)*deriv (fun a ↦rawGreen R T z r a ψ d) (φ+2*π)=R/(R^2-z^2)*deriv (fun a ↦rawGreen R T z r a ψ d) φ
  rw [←H]
theorem angular_flux_endpoints(R T z r ψ d:ℝ):
    angularFlux R T z r (2*π) ψ d=angularFlux R T z r 0 ψ d:=by
  simpa using angular_flux_periodic R T z r ψ d 0
#print axioms chord_green_eq
#print axioms chord_pos
#print axioms radial_weighted
#print axioms flux_cont
#print axioms flux_zero
#print axioms green_D
#print axioms actual_flux_eq
#print axioms actual_flux_UV
#print axioms actual_flux_cap
#print axioms angular_flux_endpoints
end AdS5CFT4.Localization.DiskPairFlux
