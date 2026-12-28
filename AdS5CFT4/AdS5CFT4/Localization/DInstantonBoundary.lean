import AdS5CFT4.Localization.DInstantonProduct
/-! # Boundary response of an angularly localized D(−1), with two nonconstant KK multipoles
Subtract the constant asymptotic gs; divide the true Green field by z⁴.
No smearing in the source or observation angle. The first derivative is
a degree-one harmonic times raw K₅, and the next jet separates the
trace and a degree-two harmonic times raw K₆. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DInstantonBoundary
open AdS5CFT4.Protected.Witten AdS5CFT4.Moduli DInstantonProduct DInstantonLaplacian
def profile (ρ A b z:ℝ) :=ρ^4/(den A b z)^4
def response (a x:E4) (ρ z:ℝ) (ν ω:FiveSphere):=
  green (point a ρ ν) (point x z ω)/z^4
theorem interior (a x:E4) (ρ:ℝ) {z:ℝ} (hz:z≠0) (ν ω:FiveSphere):
    response a x ρ z ν ω=profile ρ (A a x ρ) (ρ*cosAngle ω ν) z := by
  rw [response,chart_green];unfold profile;field_simp [hz]
private theorem den_d (A b z:ℝ):HasDerivAt (den A b) (2*z-2*b) z := by
  apply (((hasDerivAt_const z A).sub ((hasDerivAt_id' z).const_mul (2*b))).add ((hasDerivAt_id' z).pow 2)).congr_deriv
  norm_num;ring
private theorem profile_d (ρ A b z:ℝ) (H:den A b z≠0) :
    HasDerivAt (profile ρ A b) (-4*ρ^4*(2*z-2*b)/(den A b z)^5) z := by
  apply ((hasDerivAt_const z (ρ^4)).div ((den_d A b z).pow 4) (pow_ne_zero 4 H)).congr_deriv
  norm_num;field_simp [H] <;>ring
theorem leading (a x:E4) {ρ:ℝ} (hr:0<ρ) (ν ω:FiveSphere):
    Tendsto (fun z ↦response a x ρ z ν ω) (𝓝[>] 0) (𝓝 ((π^2/6)*BPSTDictionary.density ρ a x)) := by
  have P:0<A a x ρ:=by unfold A;positivity
  have h:=profile_d ρ (A a x ρ) (ρ*cosAngle ω ν) 0 (by simpa [den] using P.ne')
  have C:profile ρ (A a x ρ) (ρ*cosAngle ω ν) 0=(π^2/6)*BPSTDictionary.density ρ a x := by
    rw [BPSTDictionary.profile hr];simp [profile,den,A];field_simp [pi_ne_zero] <;>ring
  rw [←C];apply h.continuousAt.continuousWithinAt.congr';filter_upwards [self_mem_nhdsWithin] with z hz
  exact (interior a x ρ (ne_of_gt hz) ν ω).symm
theorem first_multipole (a x:E4) {ρ:ℝ} (hr:0<ρ) (ν ω:FiveSphere):
    HasDerivAt (profile ρ (A a x ρ) (ρ*cosAngle ω ν)) (8*ρ^5/(A a x ρ)^5*cosAngle ω ν) 0 := by
  have P:0<A a x ρ:=by unfold A;positivity
  apply (profile_d _ _ _ _ (by simpa [den] using P.ne')).congr_deriv
  simp [den];ring
theorem second_multipole (a x:E4) {ρ:ℝ} (hr:0<ρ) (ν ω:FiveSphere):
    deriv (deriv (profile ρ (A a x ρ) (ρ*cosAngle ω ν))) 0 /2 =
      (40*ρ^6/(A a x ρ)^6)*(cosAngle ω ν^2-1/6)+
       ((20/3:ℝ)*ρ^6/(A a x ρ)^6-4*ρ^4/(A a x ρ)^5) := by
  let c:=cosAngle ω ν
  let T:=A a x ρ
  let b:=ρ*c
  have P:0<T:=by dsimp [T,A];positivity
  have H:den T b 0≠0:=by simpa [den] using P.ne'
  have E:deriv (profile ρ T b)=ᶠ[𝓝 0] fun z ↦ -4*ρ^4*(2*z-2*b)/(den T b z)^5 := by
    filter_upwards [(den_d T b 0).continuousAt.eventually_ne H] with z hz;exact (profile_d ρ T b z hz).deriv
  have D:=(((((hasDerivAt_id' (0:ℝ)).const_mul 2).sub_const (2*b)).const_mul (-4*ρ^4)).div ((den_d T b 0).pow 5) (pow_ne_zero _ H))
  change deriv (deriv (profile ρ T b)) 0/2=40*ρ^6/T^6*(c^2-1/6)+((20/3:ℝ)*ρ^6/T^6-4*ρ^4/T^5)
  rw [E.deriv_eq];erw [D.deriv];simp [den,b,Pi.pow_apply];field_simp [P.ne'] <;>ring
#print axioms leading
#print axioms second_multipole
end AdS5CFT4.Localization.DInstantonBoundary


