import AdS5CFT4.SUSY.SchurJunctionBalance
import AdS5CFT4.Moduli.MultiCenterString

/-! Three-string junctions with actual static curved-string competitors in
the positive-charge multi-center D3 background. The axis system is a
genuine real linear isometric embedding of the charge plane in R^6, so
competitors may bend into all six transverse directions.
Physical inputs: constant axio-dilaton, metric in Einstein-frame D3
coordinates (constant rescaling of string-frame coordinates), and
classical effective Nambu--Goto legs at individually fixed (p,q) flux.
Their Einstein-frame tension is the previously derived D1 DBI+WZ
Legendre tension (with F1 sector treated separately). The source-free
chart and null-set contacts are handled by actual_static_minimum.
The SUSY local balance theorem is directly reused; new here is the
global calibration against curved legs and moving junction.
-/
noncomputable section
namespace AdS5CFT4.Moduli.Junction
open AdS5CFT4.SUSY.IIBSpin
open Matrix UpperHalfPlane Set
open scoped BigOperators RealInnerProductSpace

abbrev Plane := ℂ →ₗᵢ[ℝ] D3Transverse

def force (j : Plane) (p q : ℤ) (τ : ℍ) : D3Transverse :=
  j (junctionForce p q τ)

theorem force_norm (j : Plane) (p q : ℤ) (τ : ℍ) (h : p ≠ 0 ∨ q ≠ 0) :
    ‖force j p q τ‖ = junctionTension p q τ := by
  rw [force,j.norm_map,junctionForce,norm_mul,Complex.norm_real,chargePhase_unit _ _ _ h,mul_one,
    Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ junctionTension p q τ from Real.sqrt_nonneg _)]

theorem force_nonzero (j : Plane) (p q : ℤ) (τ : ℍ) (h : p ≠ 0 ∨ q ≠ 0) :
    force j p q τ ≠ 0 := by
  rw [force,map_ne_zero_iff j j.injective,actual_force _ _ _ h]
  exact div_ne_zero (charge_nonzero _ _ _ h)
    (by exact_mod_cast (Real.sqrt_pos.2 τ.im_pos).ne')

theorem force_sum {I : Type*} [Fintype I] (j : Plane) (p q : I → ℤ) (τ : ℍ)
    (h : ∀ i,p i ≠ 0 ∨ q i ≠ 0) (hp : ∑ i,p i = 0) (hq : ∑ i,q i = 0) :
    ∑ i,force j (p i) (q i) τ = 0 := by
  unfold force
  rw [← map_sum,(forces_balance_iff p q τ h).mpr ⟨hp,hq⟩,map_zero]

/-- For every trial junction K in the *entire* transverse R^6, the
sum of the pairwise Cauchy inequalities is independent of K by local
force balance. This is a calibration, not an assumption of planarity of
the trial curves. -/
theorem calibration {I : Type*} [Fintype I]
    (F a : I → D3Transverse) (hF : ∑ i,F i = 0) (K : D3Transverse) :
    (∑ i,⟪F i,a i⟫) ≤ ∑ i,‖F i‖ * ‖a i-K‖ := by
  calc
    _ = ∑ i,⟪F i,a i-K⟫ := by
      simp_rw [inner_sub_right,Finset.sum_sub_distrib]
      rw [←sum_inner,hF];simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ real_inner_le_norm _ _

/-- Endpoints on the outgoing physical charge rays saturate the
calibration. The positive parameter ell is the distance divided by
the tension factor. -/
def rayEnds {I : Type*} (F : I → D3Transverse) (J : D3Transverse)
    (ell : I → ℝ) : I → D3Transverse := fun i ↦ J + ell i • F i

theorem ray_calibration {I : Type*} [Fintype I] (F : I → D3Transverse)
    (hF : ∑ i,F i = 0) (J K : D3Transverse) (ell : I → ℝ) :
    (∑ i,ell i * ‖F i‖^2) ≤ ∑ i,‖F i‖ * ‖rayEnds F J ell i-K‖ := by
  have h := calibration F (rayEnds F J ell) hF K
  have E:(∑ i,⟪F i,rayEnds F J ell i⟫) = ∑ i,ell i*‖F i‖^2 := by
    simp_rw [rayEnds,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      Finset.sum_add_distrib]
    rw [←sum_inner,hF];simp
  rwa [E] at h

theorem ray_energy_eq {I : Type*} [Fintype I] (F : I → D3Transverse)
    (J : D3Transverse) (ell : I → ℝ) (he : ∀ i,0 ≤ ell i) :
    (∑ i,‖F i‖ * ‖rayEnds F J ell i-J‖) = ∑ i,ell i*‖F i‖^2 := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [rayEnds,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (he i)]
  ring

/-- Actual static configurations consist of a common regular or
source-contact junction, three independently bent NG legs with their
true original metrics and derivatives, and their respective fixed-flux
tensions. All endpoints and the chosen common junction have zero
worldvolume-spatial coordinates. The graph is kept fixed to three legs;
extra vertices, topology changes, and quantum processes are not included. -/
def junctionEnergies {k : ℕ} (α hInf : ℝ) (P : Fin k → D3Transverse)
    (Q : Fin k → ℝ) (p q : Fin 3 → ℤ) (τ : ℍ) (a : Fin 3 → D3Transverse) : Set ℝ :=
  {E | ∃ (K : D3Transverse) (e : Fin 3 → ℝ),
    (∀ i,K ≠ a i ∧ e i ∈ staticStringEnergies α hInf P Q K (a i)) ∧
    E = ∑ i,junctionTension (p i) (q i) τ * e i}

/-- A globally calibrated attained minimum for this genuine static
three-leg configuration space. It uses no independent input about the
shape of minimizing competitors or constancy of their warp factor. -/
theorem actual_junction_minimum {k : ℕ} (hk : 0 < k) {α hInf : ℝ}
    (hα : 0 < α) (hc : 0 ≤ hInf)
    (P : Fin k → D3Transverse) (Q : Fin k → ℝ) (hQ : ∀ i,0 < Q i)
    (j : Plane) (p q : Fin 3 → ℤ) (τ : ℍ) (hpq : ∀ i,p i ≠ 0 ∨ q i ≠ 0)
    (hp : ∑ i,p i = 0) (hq : ∑ i,q i = 0)
    (J : D3Transverse) (ell : Fin 3 → ℝ) (he : ∀ i,0 < ell i) :
    let F := fun i ↦ force j (p i) (q i) τ
    IsLeast (junctionEnergies α hInf P Q p q τ (rayEnds F J ell))
      (stringTension α * ∑ i,ell i * ‖F i‖^2) := by
  let F := fun i : Fin 3 ↦ force j (p i) (q i) τ
  let a := rayEnds F J ell
  have hF : ∑ i,F i = 0 := force_sum j p q τ hpq hp hq
  have hT : ∀ i,‖F i‖ = junctionTension (p i) (q i) τ := fun i ↦ force_norm _ _ _ _ (hpq i)
  have hTa : 0 ≤ stringTension α := inv_nonneg.mpr (stringScale_pos hα).le
  have hn : ∀ i,J ≠ a i := by
    intro i H
    have E : ell i • F i = 0 := by
      have V : a i-J = 0 := sub_eq_zero.mpr H.symm
      simpa [a,rayEnds] using V
    exact (smul_ne_zero (he i).ne' (force_nonzero _ _ _ _ (hpq i))) E
  change IsLeast (junctionEnergies α hInf P Q p q τ a) _
  constructor
  · let e := fun i : Fin 3 ↦ stringTension α * ‖a i-J‖
    refine ⟨J,e,fun i ↦ ⟨hn i,(actual_static_minimum hk hα hc P Q hQ (hn i)).1⟩,?_⟩
    simp_rw [←hT]
    rw [←ray_energy_eq F J ell (fun i ↦ (he i).le),Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold e a;ring
  · rintro E ⟨K,e,Ke,rfl⟩
    calc
      _ ≤ stringTension α*(∑ i,‖F i‖ * ‖a i-K‖) :=
        mul_le_mul_of_nonneg_left (ray_calibration F hF J K ell) hTa
      _ = ∑ i,junctionTension (p i) (q i) τ * (stringTension α*‖a i-K‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [←hT];ring
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((actual_static_minimum hk hα hc P Q hQ (Ke i).1).2 (Ke i).2)
        (Real.sqrt_nonneg _)

#print axioms calibration
#print axioms actual_junction_minimum
end AdS5CFT4.Moduli.Junction
