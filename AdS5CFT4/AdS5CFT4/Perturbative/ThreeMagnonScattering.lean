import AdS5CFT4.Perturbative.ThreeMagnonTrace

/-! # Scalar three-magnon coordinate scattering at one loop

The adjacent unlike bonds are the actual (1−P) terms. Summing six ordered
plane waves gives an eigenfunction even when all three impurities touch:
the two collision equations cancel the two blocked hops independently.
This is scalar SU(2) factorization, not a PSU(2,2|4) matrix Yang–Baxter
theorem. Singular/coincident momenta can give a zero vector. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon
set_option linter.unusedSimpArgs false
abbrev Wv := ℤ → ℤ → ℤ → ℂ
def mono (u v w : ℂ) : Wv := fun x y z => u^x*v^y*w^z
def D (u v : ℂ) : ℂ := 1+u*v-2*u
def scatter (u v : ℂ) : ℂ := -D v u/D u v
def B (u v w : ℂ) : ℂ := D u v*D u w*D v w
def alt (u v w : ℂ) (f : ℂ → ℂ → ℂ → ℂ) : ℂ :=
  B u v w*f u v w - B v u w*f v u w - B u w v*f u w v +
  B w u v*f w u v + B v w u*f v w u - B w v u*f w v u
def wave (u v w : ℂ) : Wv := fun x y z => alt u v w (fun a b c=>mono a b c x y z)

def leftC (f : Wv) (x z : ℤ) : ℂ := f x x z+f (x+1) (x+1) z-2*f x (x+1) z
def rightC (f : Wv) (x y : ℤ) : ℂ := f x y y+f x (y+1) (y+1)-2*f x y (y+1)
def freeH (f : Wv) (x y z : ℤ) : ℂ := 6*f x y z -
  f (x-1) y z-f (x+1) y z-f x (y-1) z-f x (y+1) z-f x y (z-1)-f x y (z+1)
def epsilon (p : ℂ) := 2-p-p⁻¹
def en (u v w : ℂ) := epsilon u+epsilon v+epsilon w

theorem two_contact (u v : ℂ) {a b : ℂ} (h : D u v≠0) :
    a*D v u+b*D u v=0 ↔ b=a*scatter u v := by
  unfold scatter
  constructor
  · intro H;field_simp;linear_combination H
  · rintro rfl;field_simp;ring

theorem exchange_unit (u v : ℂ) (h : D u v≠0) (g : D v u≠0) :
    scatter u v*scatter v u=1 := by unfold scatter;field_simp

theorem mono_left (u v w : ℂ) (hu : u≠0) (hv : v≠0) (x z : ℤ) :
    leftC (mono u v w) x z=mono u v w x x z*D v u := by
  simp [leftC,mono,D,zpow_add₀ hu,zpow_add₀ hv];ring

theorem mono_right (u v w : ℂ) (hv : v≠0) (hw : w≠0) (x y : ℤ) :
    rightC (mono u v w) x y=mono u v w x y y*D w v := by
  simp [rightC,mono,D,zpow_add₀ hv,zpow_add₀ hw];ring

theorem mono_free (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0) (x y z : ℤ) :
    freeH (mono u v w) x y z=en u v w*mono u v w x y z := by
  simp [freeH,mono,en,epsilon,zpow_add₀ hu,zpow_add₀ hv,zpow_add₀ hw,
    zpow_sub₀ hu,zpow_sub₀ hv,zpow_sub₀ hw,div_eq_mul_inv];ring

theorem left_cancel (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0) (x z : ℤ) :
    leftC (wave u v w) x z=0 := by
  have e : leftC (wave u v w) x z=alt u v w (fun a b c =>leftC (mono a b c) x z) := by
    unfold leftC wave alt; dsimp only; ring
  rw [e]
  simp only [alt,mono_left _ _ _ hu hv,mono_left _ _ _ hv hu,
    mono_left _ _ _ hu hw,mono_left _ _ _ hw hu,mono_left _ _ _ hv hw,mono_left _ _ _ hw hv,B,mono]
  ring

theorem right_cancel (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0) (x y : ℤ) :
    rightC (wave u v w) x y=0 := by
  have e : rightC (wave u v w) x y=alt u v w (fun a b c =>rightC (mono a b c) x y) := by
    unfold rightC wave alt; dsimp only; ring
  rw [e]
  simp only [alt,mono_right _ _ _ hu hv,mono_right _ _ _ hv hu,
    mono_right _ _ _ hu hw,mono_right _ _ _ hw hu,mono_right _ _ _ hv hw,mono_right _ _ _ hw hv,B,mono]
  ring

theorem free_wave (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0) (x y z : ℤ) :
    freeH (wave u v w) x y z=en u v w*wave u v w x y z := by
  have e : freeH (wave u v w) x y z=alt u v w (fun a b c => freeH (mono a b c) x y z) := by
    unfold freeH wave alt; dsimp only;ring
  rw [e]
  simp only [wave,alt,mono_free _ _ _ hu hv hw,mono_free _ _ _ hv hu hw,
    mono_free _ _ _ hu hw hv,mono_free _ _ _ hw hu hv,mono_free _ _ _ hv hw hu,mono_free _ _ _ hw hv hu,en]
  ring

/-- The two interior gaps permit both hops precisely if the intermediate
site is unoccupied. At triple adjacency both conditions are false. -/
def lineH (f : Wv) (x y z : ℤ) : ℂ :=
  (2*f x y z-f (x-1) y z-f x y (z+1)) +
  (if x+1<y then 2*f x y z-f (x+1) y z-f x (y-1) z else 0) +
  (if y+1<z then 2*f x y z-f x (y+1) z-f x y (z-1) else 0)

theorem adjacent_reduction (f : Wv) {x y z : ℤ} (hxy : x<y) (hyz : y<z)
    (L : leftC f x z=0) (R : rightC f x y=0) : lineH f x y z= freeH f x y z := by
  unfold lineH freeH
  unfold leftC at L
  unfold rightC at R
  by_cases a : x+1<y <;> by_cases b : y+1<z <;> simp only [a,b,ite_true,ite_false]
  · ring
  · have hz : z=y+1 := by omega
    subst z; simp only [add_sub_cancel_right] at *;linear_combination R
  · have hy : y=x+1 := by omega
    subst y; simp only [add_sub_cancel_right] at *;linear_combination L
  · have hz : z=y+1 := by omega
    have hy : y=x+1 := by omega
    subst z;subst y;simp only [add_sub_cancel_right] at *;linear_combination L+R

theorem three_particle_scattering (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0)
    {x y z : ℤ} (hxy : x<y) (hyz : y<z) :
    lineH (wave u v w) x y z=en u v w*wave u v w x y z := by
  rw [adjacent_reduction _ hxy hyz (left_cancel u v w hu hv hw x z) (right_cancel u v w hu hv hw x y),free_wave _ _ _ hu hv hw]

end AdS5CFT4.Perturbative.ThreeMagnon
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.three_particle_scattering
