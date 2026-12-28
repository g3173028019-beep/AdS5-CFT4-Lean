import AdS5CFT4.Perturbative.CoulombMassiveMoments
import Mathlib.Data.Matrix.Basis

/-! # Actual finite-color W-pair multiplicity for external probe U(1)

The breaking U(N+1)→U(N)×U(1) is represented by a diagonal probe
generator supported on the last color. Its commutator with each
actual off-diagonal matrix unit gives the integer relative charge.
There are N complex charged pairs, not N² massless adjoints.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.CoulombMassive
open Matrix
open Real
open scoped BigOperators

def charge (N : ℕ) (i : Fin (N+1)) : ℝ := if i=Fin.last N then 1 else 0
def H (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := diagonal (charge N)
def E {N : ℕ} (i j : Fin (N+1)) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ := Matrix.single i j 1

theorem actual_root_charge (N : ℕ) (i j : Fin (N+1)) :
    H N * E i j - E i j * H N=(charge N i-charge N j) • E i j := by
  ext a b
  by_cases h : i=a ∧ j=b
  · obtain ⟨rfl,rfl⟩:=h
    simp [H,E,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.single_apply,Matrix.smul_apply,
      smul_eq_mul]
  · simp [H,E,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.single_apply,Matrix.smul_apply,
      smul_eq_mul,h]

theorem probe_charge (N : ℕ) (i : Fin N) : charge N i.castSucc=0 := by
  simp [charge,Fin.castSucc_ne_last]

theorem last_charge (N : ℕ) : charge N (Fin.last N)=1 := by simp [charge]

theorem actual_W_oriented_count (N : ℕ) :
    (∑ i : Fin (N+1),∑ j : Fin (N+1),(charge N i-charge N j)^4)=2*(N:ℝ) := by
  have H (i : Fin (N+1)) :
      (∑ j : Fin (N+1),(charge N i-charge N j)^4) =
        (N:ℝ)*(charge N i)^4+(charge N i-1)^4 := by
    rw [Fin.sum_univ_castSucc]
    simp [probe_charge,last_charge]
  simp_rw [H]
  rw [Fin.sum_univ_castSucc]
  simp [probe_charge,last_charge]
  ring

theorem physical_W_pairs (N : ℕ) :
    (1/2:ℝ)*(∑ i : Fin (N+1),∑ j : Fin (N+1),(charge N i-charge N j)^4)=N := by
  rw [actual_W_oriented_count]
  ring

#print axioms actual_root_charge
#print axioms physical_W_pairs
end AdS5CFT4.Perturbative.CoulombMassive
