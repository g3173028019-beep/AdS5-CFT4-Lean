import AdS5CFT4.Protected.D3Hamiltonian
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Fixed-charge radial stability and when an expanded D3 exists
Radius is nonzero here: a collapsed pointlike limit is not counted as an
expanded sphere, and cannot evade its exclusion bound. For s>0, s is the
squared wrapped radius relative to L, not the radius. Only BPS-saturating
positive-charge branches are counted; higher-energy extrema are not excluded. -/
noncomputable section
namespace AdS5CFT4.Protected.D3
open Real Filter
open scoped Topology

def SphereBPS (p s : ℝ) : Prop :=
  0<s ∧ s≤1 ∧ ∃ ν, 0<1-(1-s)*ν^2 ∧ PS s ν=p ∧ ES s ν=p
def AdSBPS (p s : ℝ) : Prop :=
  0<s ∧ ∃ ν, 0<1+s-ν^2 ∧ PA s ν=p ∧ EA s ν=p

theorem sphere_radius {p s : ℝ} (hp : 0<p) : SphereBPS p s ↔ s=p ∧ p≤1 := by
  constructor
  · rintro ⟨hs,h1,ν,ht,hp',he⟩
    rcases eq_or_lt_of_le h1 with eq|hlt
    · subst s
      rw [(maximal ν).1] at hp'
      simp [←hp']
    · rw [sphere_legendre hs hlt ht,hp'] at he
      exact ⟨((sphere_bound hs hlt hp.le).2.mp he).symm,
        by linarith [(sphere_bound hs hlt hp.le).2.mp he]⟩
  · rintro ⟨rfl,h1⟩
    refine ⟨hp,h1,1,by simpa using hp,(unit_angular_velocity hp).1,?_⟩
    rcases eq_or_lt_of_le h1 with eq|hlt
    · subst s;exact (maximal 1).2
    · rw [sphere_legendre hp hlt (by simpa using hp),(unit_angular_velocity hp).1]
      exact (sphere_bound hp hlt hp.le).2.mpr rfl

theorem ads_radius {p s : ℝ} (hp : 0<p) : AdSBPS p s ↔ s=p := by
  constructor
  · rintro ⟨hs,ν,ht,hp',he⟩
    rw [ads_legendre hs ht,hp'] at he
    exact ((ads_bound hs hp.le).2.mp he).symm
  · rintro rfl
    refine ⟨hp,1,by simpa using hp,(unit_angular_velocity hp).2,?_⟩
    rw [ads_legendre hp (by simpa using hp),(unit_angular_velocity hp).2]
    exact (ads_bound hp hp.le).2.mpr rfl

/-- Rationalized exact energy gap, hence strict radial stability for 0<s<1 off BPS. -/
theorem sphere_gap {s p : ℝ} (hs : 0<s) (h1 : s<1) (hp : 0<p) :
    (sphereH s p-p)*(sphereH s p+p) = (s/(1-s))*(s-p)^2 := by
  have h : 0 ≤ p^2+s/(1-s)*(p-s)^2 := by positivity
  have e := Real.sq_sqrt h
  unfold sphereH
  linear_combination e

theorem ads_gap {s p : ℝ} (hs : 0<s) (hp : 0<p) :
    (adsH s p-p)*(adsH s p+p+2*s^2) = s*(s-p)^2 := by
  have e := Real.sq_sqrt (show 0≤(1+s)*(p^2+s^3) by positivity)
  unfold adsH
  linear_combination e

theorem stationary_sphere {p : ℝ} (hp : 0<p) (h1 : p<1) :
    IsLocalMin (fun s => sphereH s p) p ∧ deriv (fun s => sphereH s p) p=0 := by
  have h : IsLocalMin (fun s => sphereH s p) p := by
    filter_upwards [lt_mem_nhds hp,gt_mem_nhds h1] with s hs hs'
    change sphereH p p≤sphereH s p
    rw [(sphere_bound hp h1 hp.le).2.mpr rfl]
    exact (sphere_bound hs hs' hp.le).1
  exact ⟨h,h.deriv_eq_zero⟩

theorem stationary_ads {p : ℝ} (hp : 0<p) :
    IsLocalMin (fun s => adsH s p) p ∧ deriv (fun s => adsH s p) p=0 := by
  have h : IsLocalMin (fun s => adsH s p) p := by
    filter_upwards [lt_mem_nhds hp] with s hs
    change adsH p p≤adsH s p
    rw [(ads_bound hp hp.le).2.mpr rfl]
    exact (ads_bound hs hp.le).1
  exact ⟨h,h.deriv_eq_zero⟩

end AdS5CFT4.Protected.D3
#print axioms AdS5CFT4.Protected.D3.sphere_radius
#print axioms AdS5CFT4.Protected.D3.ads_radius
#print axioms AdS5CFT4.Protected.D3.stationary_sphere
