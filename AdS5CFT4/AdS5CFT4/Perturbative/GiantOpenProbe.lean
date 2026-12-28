import AdS5CFT4.Perturbative.GiantOpenColor
import Mathlib.Algebra.Group.Fin.Basic
/-! # Actual nonzero open one-impurity polynomial states

At rank J (J≥2), let the vacuum matrix cyclically shift the color
basis, and the brane matrix be diagonal with its zero eigenspace at
color zero. The cofactor reads the individual internal insertion
position, whereas both endpoint words vanish on this probe. The varied
nonzero diagonal eigenvalues distinguish *all* internal positions.
No large-N norm or closed trace quotient is implied by this probe.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantOpen
open Matrix Finset Fin.NatCast

def shift {J : ℕ} [NeZero J] (k : Fin J) : Matrix (Fin J) (Fin J) ℂ :=
  fun i j => if j=i+k then 1 else 0

theorem shift_read {J : ℕ} [NeZero J] (k : Fin J) (A : Matrix (Fin J) (Fin J) ℂ) (i j : Fin J) :
    (shift k*A) i j=A (i+k) j := by
  simp [shift,Matrix.mul_apply,ite_mul]

theorem shift_mul {J : ℕ} [NeZero J] (k r : Fin J) : shift k*shift r=shift (k+r) := by
  ext i j
  rw [shift_read]
  simp [shift,add_assoc]

theorem shift_pow {J : ℕ} [NeZero J] (n : ℕ) :
    (shift (1:Fin J))^n=shift (n:Fin J) := by
  induction n with
  | zero => ext i j; simp [shift,Matrix.one_apply,eq_comm]
  | succ n ih => rw [pow_succ,ih,shift_mul,Nat.cast_succ]

theorem shift_diag_return {J : ℕ} [NeZero J] (z : Fin J→ℂ) (k r : Fin J)
    (h : k+r=0) : (shift k*Matrix.diagonal z*shift r) 0 0=z k := by
  rw [Matrix.mul_assoc,shift_read,Matrix.diagonal_mul]
  simp [shift,h]

def oneImpurity {J : ℕ} [NeZero J] (z : Fin J→ℂ) (k : ℕ) : ℂ :=
  marked (Matrix.diagonal z)
    ((shift (1:Fin J))^k*Matrix.diagonal z*(shift (1:Fin J))^(J-k))

theorem actual_single_color {J : ℕ} [NeZero J] (z : Fin J→ℂ) (h : z 0=0)
    (k : ℕ) (hk : k≤J) :
    oneImpurity z k=(∏ j ∈ Finset.univ.erase 0,z j)*z (k:Fin J) := by
  rw [oneImpurity,singular_probe _ 0 h,shift_pow,shift_pow,shift_diag_return z]
  rw [←Nat.cast_add,Nat.add_sub_of_le hk]
  simp

/-- A single-impurity wave is a genuine independent family of
determinant-marked polynomial observables, modulo the factorized
endpoint channel. This witness already works at rank J. -/
theorem internal_independent {J : ℕ} [NeZero J] (c : Fin J→ℂ) (hc : c 0=0)
    (H : ∀ z : Fin J→ℂ, z 0=0 → ∑ k,c k*oneImpurity z k.val=0) : c=0 := by
  classical
  have Q (z : Fin J→ℂ) (hz : z 0=0) (hn : ∀ i, i≠0 → z i≠0) :
      ∑ k,c k*z k=0 := by
    have T:=H z hz
    have hk (k : Fin J) : oneImpurity z k.val=(∏ j ∈ Finset.univ.erase 0,z j)*z k := by
      rw [actual_single_color z hz _ k.isLt.le,Fin.cast_val_eq_self]
    simp_rw [hk] at T
    have E : ∑ k,c k*((∏ j ∈ Finset.univ.erase 0,z j)*z k)=
        (∏ j ∈ Finset.univ.erase 0,z j)*(∑ k,c k*z k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [E] at T
    exact (mul_eq_zero.mp T).resolve_left (Finset.prod_ne_zero_iff.mpr
      (fun i hi=>hn i (Finset.mem_erase.mp hi).1))
  let z0 : Fin J→ℂ := fun k => if k=0 then 0 else 1
  have A := Q z0 (by simp [z0]) (by intro i hi; simp [z0,hi])
  funext k
  by_cases hk : k=0
  · simpa [hk] using hc
  let z1 := Function.update z0 k 2
  have B := Q z1 (by simp [z1,z0,Ne.symm hk])
    (by intro i hi; by_cases h : i=k <;> simp [z1,z0,hi,h])
  have C : ∑ i,c i*z1 i=∑ i,c i*z0 i+c k := by
    rw [←Finset.sum_erase_add _ (fun i=>c i*z1 i) (Finset.mem_univ k),
      ←Finset.sum_erase_add _ (fun i=>c i*z0 i) (Finset.mem_univ k)]
    have e : ∑ i ∈ Finset.univ.erase k,c i*z1 i=∑ i ∈ Finset.univ.erase k,c i*z0 i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [z1,(Finset.mem_erase.mp hi).1]
    rw [e]
    simp [z1,z0,hk]
    ring
  rw [C,A,zero_add] at B
  exact B

#print axioms actual_single_color
#print axioms internal_independent
end AdS5CFT4.Perturbative.GiantOpen
