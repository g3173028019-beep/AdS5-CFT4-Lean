import AdS5CFT4.Moduli.SphereModeCost

/-! Exact finite-rank, finite-shell thermal eigenvalue action. Each
bosonic oscillator contributes −log Z_B and each fermionic oscillator
−log Z_F, with *different signs and arguments* of the same log kernel.
Recover the mode coefficients used in the large-N limit from this
product of determinants; it is not a presumed holonomy action. -/
noncomputable section
namespace AdS5CFT4.Moduli.Letters
open Finset Holonomy
open scoped BigOperators

def bWeight (y : ℝ) (s j : ℕ) := y^s*(y^2)^j
def dS (j : ℕ) : ℝ := 6*(Module.finrank ℂ (descend 0 0 j):ℝ)
def dV (j : ℕ) : ℝ := ((Module.finrank ℂ (descend 2 0 j)+Module.finrank ℂ (descend 0 2 j):ℕ):ℝ)
def dW (j : ℕ) : ℝ := 4*((Module.finrank ℂ (descend 1 0 j)+Module.finrank ℂ (descend 0 1 j):ℕ):ℝ)

def shellLogs {N : ℕ} (U : Fin N→ℂ) (y : ℝ) (j : ℕ) :=
  -dS j*oscLog U (bWeight y 2 j) - dV j*oscLog U (bWeight y 4 j) +
    dW j*oscLog U (-(bWeight y 3 j))
def determinantAction {N : ℕ} (U : Fin N→ℂ) (y r : ℝ) (cutoff : ℕ) :=
  haarAbel U r + ∑j∈range cutoff,shellLogs U y j

private theorem bpow (y : ℝ) (s j n : ℕ) : (bWeight y s j)^n=bWeight (y^n) s j := by
  simp only [bWeight,mul_pow,←pow_mul]
  rw [show s*n=n*s by ring,show 2*j*n=n*2*j by ring]

theorem letter_weights (y : ℝ) (n j : ℕ) :
    bosonShell (y^n) j=dS j*(bWeight y 2 j)^n+dV j*(bWeight y 4 j)^n ∧
    fermionShell (y^n) j=dW j*(bWeight y 3 j)^n := by
  simp only [bpow,bosonShell,fermionShell,dS,dV,dW,bWeight]
  constructor <;> ring

private theorem shell_log_modes {N : ℕ} (U : Fin N→ℂ) (u : ∀i,‖U i‖=1) (j : ℕ)
    {y : ℝ} (hy : 0≤y) (h1 : y<1) :
    HasSum (fun n : ℕ ↦ (-bosonShell (y^n) j+(-1:ℝ)^n*fermionShell (y^n) j)*
      ‖tracePow U n‖^2/n) (shellLogs U y j) := by
  have small (s : ℕ) (pos : 0<s) : |bWeight y s j|<1 := by
    rw [abs_of_nonneg (by unfold bWeight; positivity : 0≤bWeight y s j)]
    unfold bWeight
    have q := pow_lt_one₀ hy h1 pos.ne'
    exact (mul_le_of_le_one_right (pow_nonneg hy s) (pow_le_one₀ (sq_nonneg _) (by nlinarith))).trans_lt q
  have s := (oscillator_modes U u (small 2 (by decide))).mul_left (-dS j)
  have v := (oscillator_modes U u (small 4 (by decide))).mul_left (dV j)
  have f := (oscillator_modes U u (show |-(bWeight y 3 j)|<1 by rw [abs_neg]; exact small 3 (by decide))).mul_left (dW j)
  have h := (s.sub v).add f
  convert h using 1
  · funext n
    rw [(letter_weights y n j).1,(letter_weights y n j).2]
    rw [show (-(bWeight y 3 j))^n=(-1:ℝ)^n*(bWeight y 3 j)^n by rw [←mul_pow]; simp]
    ring
  · rfl

theorem finite_determinant_modes {N : ℕ} (U : Fin N→ℂ) (u : ∀i,‖U i‖=1) (cutoff : ℕ)
    {y r : ℝ} (hy : 0≤y) (h1 : y<1) (hr : |r|<1) :
    HasSum (fun n : ℕ ↦ (regulatedCost y r n cutoff*‖tracePow U n‖^2-r^n*N)/n)
      (determinantAction U y r cutoff) := by
  have h := (haar_modes U u hr).add (hasSum_sum (s:=range cutoff) (fun j _ ↦ shell_log_modes U u j hy h1))
  convert h using 1
  · funext n
    simp only [Pi.add_apply,Finset.sum_apply,regulatedCost]
    simp only [← Finset.sum_div,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum]
    ring
  · rfl

#print axioms finite_determinant_modes
end AdS5CFT4.Moduli.Letters
