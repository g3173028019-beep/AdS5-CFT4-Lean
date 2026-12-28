import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! # The actual maximal-giant one-impurity projected neighbor operator

Input: planar one-loop maximal-giant Hamiltonian for a holomorphic Z
impurity on the Y-vacuum word, Berenstein--Vázquez hep-th/0501078
Eqs.(3.12)-(3.17), coefficient λ/(8π²). The two endpoint slots cannot
contain the brane matrix Z; projected output hops are zero but the
boundary diagonal terms remain. Here J=L−1 and positions k=1,...,J−1.
The previous cofactor identity independently derives the factorization
of the excluded endpoint words. The complete diagrammatic large-N
norm and projection are physical inputs, not proved by this chain.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantOpen
open Matrix Finset
abbrev Sites (n : ℕ) := Fin (n+1)
def pos {n : ℕ} (i : Sites n) : ℕ := i.val+1

/-- Local projected 1−P entry; all marked bonds, including the two
boundary bonds, are retained. Both input and output positions are interior. -/
def bond (l k j : ℕ) : ℝ :=
  (if k=l then (if j=k then 1 else 0)-(if j=l+1 then 1 else 0) else 0)+
  (if k=l+1 then (if j=k then 1 else 0)-(if j=l then 1 else 0) else 0)

theorem actual_bond_sum (J k j : ℕ) (hk : 0<k) (hkJ : k<J) :
    (∑ l ∈ Finset.range J,bond l k j)=
      (if j=k then 2 else 0)-(if j=k+1 then 1 else 0)-(if j=k-1 then 1 else 0) := by
  classical
  have A : ∑ l ∈ Finset.range J,
      (if k=l then (if j=k then (1:ℝ) else 0)-(if j=l+1 then 1 else 0) else 0)=
      (if j=k then 1 else 0)-(if j=k+1 then 1 else 0) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h;exact (h (Finset.mem_range.mpr hkJ)).elim
  have B : ∑ l ∈ Finset.range J,
      (if k=l+1 then (if j=k then (1:ℝ) else 0)-(if j=l then 1 else 0) else 0)=
      (if j=k then 1 else 0)-(if j=k-1 then 1 else 0) := by
    rw [Finset.sum_eq_single (k-1)]
    · rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg (by omega)]
    · intro h;exact (h (Finset.mem_range.mpr (by omega))).elim
  simp only [bond,Finset.sum_add_distrib,A,B]
  by_cases h : j=k <;> simp [h] <;> ring

def H (n : ℕ) : Matrix (Sites n) (Sites n) ℝ :=
  fun i j=>∑ l ∈ Finset.range (n+2),bond l (pos i) (pos j)

theorem actual_matrix (n : ℕ) (i j : Sites n) :
    H n i j=(if j=i then 2 else 0)-
      (if j.val=i.val+1 then 1 else 0)-
      (if j.val+1=i.val then 1 else 0) := by
  rw [H,actual_bond_sum _ _ _ (by unfold pos;omega) (by have:=i.isLt;unfold pos;omega)]
  simp only [pos,Fin.val_inj,add_left_inj,Nat.add_sub_cancel]

/-- Zero extension at the endpoints of the genuine finite position interval. -/
def extend (n : ℕ) (f : Sites n→ℝ) (k : ℕ) : ℝ :=
  if h : 0<k ∧ k<n+2 then f ⟨k-1,by omega⟩ else 0

theorem extend_interior (n : ℕ) (f : Sites n→ℝ) (i : Sites n) :
    extend n f (i.val+1)=f i := by
  unfold extend
  rw [dif_pos ⟨by omega,by have:=i.isLt;omega⟩]
  congr 1

theorem actual_apply (n : ℕ) (f : Sites n→ℝ) (i : Sites n) :
    (H n *ᵥ f) i=2*f i-extend n f i.val-extend n f (i.val+2) := by
  change ∑ j,H n i j*f j=_
  simp_rw [actual_matrix,sub_mul,Finset.sum_sub_distrib]
  have A : ∑ j : Sites n,(if j=i then (2:ℝ) else 0)*f j=2*f i := by simp [ite_mul]
  have B : ∑ j : Sites n,(if j.val=i.val+1 then (1:ℝ) else 0)*f j=extend n f (i.val+2) := by
    unfold extend
    by_cases h : i.val+1<n+1
    · rw [dif_pos ⟨by omega,by omega⟩,Finset.sum_eq_single ⟨i.val+1,h⟩]
      · simp
      · intro b _ hb
        have e : b.val≠i.val+1 := fun eq=>hb (Fin.ext eq)
        simp [e]
      · simp
    · rw [dif_neg (by omega)]
      apply Finset.sum_eq_zero
      intro j _
      have e : j.val≠i.val+1 := by have:=j.isLt;omega
      simp [e]
  have C : ∑ j : Sites n,(if j.val+1=i.val then (1:ℝ) else 0)*f j=extend n f i.val := by
    unfold extend
    by_cases h : (0 : ℕ) < i.val
    · have hi : i.val-1<n+1 := by have:=i.isLt;omega
      rw [dif_pos ⟨h,by have:=i.isLt;omega⟩,Finset.sum_eq_single ⟨i.val-1,hi⟩]
      · change (if i.val-1+1=i.val then (1:ℝ) else 0)*f _ = _
        rw [if_pos (by omega),one_mul]
      · intro b _ hb
        have e : b.val+1≠i.val := fun eq=>hb (Fin.ext (by change b.val=i.val-1;omega))
        simp [e]
      · simp
    · rw [dif_neg (by omega)]
      apply Finset.sum_eq_zero
      intro j _
      simp [show j.val+1≠i.val by omega]
  rw [A,B,C]
  ring

#print axioms actual_bond_sum
#print axioms actual_apply
end AdS5CFT4.Perturbative.GiantOpen
