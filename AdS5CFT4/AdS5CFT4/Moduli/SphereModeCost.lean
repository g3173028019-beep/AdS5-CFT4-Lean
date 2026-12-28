import AdS5CFT4.Moduli.SphereGeometricLetters
import AdS5CFT4.Moduli.SphereHolonomy

/-! Assemble the actual positive bosonic and antiperiodic fermionic
thermal traces with the Haar repulsion. Check *all* windings, not just
the nearest singularity of an unprojected one-letter partition function. -/
noncomputable section
namespace AdS5CFT4.Moduli.Letters
open Finset Filter
open scoped Topology BigOperators

def modeCost (y : ℝ) (n : ℕ) := 1-ZB (y^n)+(-1:ℝ)^n*ZF (y^n)
def regulatedCost (y r : ℝ) (n cutoff : ℕ) :=
  r^n-(∑j∈range cutoff,bosonShell (y^n) j) +
    (-1:ℝ)^n*(∑j∈range cutoff,fermionShell (y^n) j)

theorem cutoff_cost {y : ℝ} (hy : 0≤y) (h1 : y<1) {n : ℕ} (hn : 0<n) :
    Tendsto (fun k ↦ regulatedCost y 1 n k) atTop (𝓝 (modeCost y n)) := by
  have h := true_single_particle (pow_nonneg hy n) (pow_lt_one₀ hy h1 hn.ne')
  have b : Tendsto (fun k ↦ ∑j∈range k,bosonShell (y^n) j) atTop (𝓝 (ZB (y^n))) := by
    simpa only [ZB,h.1.tsum_eq] using h.1.tendsto_sum_nat
  have f : Tendsto (fun k ↦ ∑j∈range k,fermionShell (y^n) j) atTop (𝓝 (ZF (y^n))) := by
    simpa only [ZF,h.2.tsum_eq] using h.2.tendsto_sum_nat
  simpa [regulatedCost,modeCost] using ((tendsto_const_nhds (x:=(1:ℝ))).sub b).add (f.const_mul ((-1:ℝ)^n))

theorem first_winding (y : ℝ) : modeCost y 1=1-ZB y-ZF y := by simp [modeCost,sub_eq_add_neg]

private theorem fermion_nonneg {u : ℝ} (hu : 0≤u) (h1 : u<1) : 0≤ZF u := by
  rw [ZF,(true_single_particle hu h1).2.tsum_eq]
  have h : 0<1-u^2 := sub_pos.mpr (pow_lt_one₀ hu h1 (by decide))
  positivity

theorem cost_lower {y : ℝ} (hy : 0≤y) (h1 : y<1) {n : ℕ} (hn : 0<n) :
    1-ZB (y^n)-ZF (y^n) ≤ modeCost y n := by
  have h := fermion_nonneg (pow_nonneg hy n) (pow_lt_one₀ hy h1 hn.ne')
  have hneg : -1≤(-1:ℝ)^n := by
    have : |(-1:ℝ)^n|=1 := by simp
    exact (abs_le.mp this.le).1
  unfold modeCost
  nlinarith [mul_nonneg (by linarith : 0≤1+(-1:ℝ)^n) h]

theorem all_windings_stable {y : ℝ} (hy : 0≤y) (hs : y<yH) {n : ℕ} (hn : 0<n) :
    0<modeCost y n := by
  have h1 := hs.trans yH_range.2
  have he : y^n≤y := by
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]; exact mul_le_of_le_one_left hy (pow_le_one₀ hy h1.le)
  exact ((hagedorn_sign (pow_nonneg hy _) (he.trans_lt h1)).1.mpr (he.trans_lt hs)).trans_le
    (cost_lower hy h1 hn)

theorem only_first_critical : modeCost yH 1=0 ∧ ∀n : ℕ,1<n → 0<modeCost yH n := by
  obtain ⟨hp,h1⟩ := yH_range
  refine ⟨(first_winding _).trans ((hagedorn_sign hp.le h1).2.1.mpr rfl),?_⟩
  intro n hn
  have he : yH^n<yH := by
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [pow_succ]
    exact mul_lt_of_lt_one_left hp (pow_lt_one₀ hp.le h1 (by omega))
  exact ((hagedorn_sign (pow_nonneg hp.le _) (he.trans h1)).1.mpr he).trans_le
    (cost_lower hp.le h1 (by omega))

#print axioms cutoff_cost
#print axioms only_first_critical
end AdS5CFT4.Moduli.Letters
