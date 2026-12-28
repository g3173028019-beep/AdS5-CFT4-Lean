import Mathlib

/-! The finite-cutoff bottom determinant, Ekhammar–Georgoudis–Gromov
arXiv:2611.21843v1 Eqs. (6)-(7): det(U+H), Uᵢⱼ=1ᵢ ≤ ⱼ, where H is
the source's actual integrated Q-function kernel. The exact left
finite-difference preconditioner preserves every finite determinant,
including the last row. No trace-class or limiting determinant
statement is made for the infinite matrices or physical kernel. -/
namespace AdS5CFT4.Perturbative.KonishiSOv
open Matrix
open scoped BigOperators
variable {R : Type*} [CommRing R] {n:ℕ}

def vacuum (n:ℕ):Matrix (Fin n) (Fin n) R :=
  fun i j=>if i ≤ j then 1 else 0
def shift (n:ℕ):Matrix (Fin n) (Fin n) R :=
  fun i j=>if j.val=i.val+1 then 1 else 0
def rowDifference(n:ℕ):Matrix (Fin n) (Fin n) R := 1-shift n

theorem shift_entry (H:Matrix (Fin n) (Fin n) R)(i j:Fin n):
    (shift (R:=R) n*H) i j =
      if h:i.val+1<n then H ⟨i.val+1,h⟩ j else 0:=by
  classical
  rw [Matrix.mul_apply]
  by_cases h:i.val+1<n
  · rw [dif_pos h]
    let k:Fin n:=⟨i.val+1,h⟩
    rw [Finset.sum_eq_single k]
    · simp [shift,k]
    · intro l L N
      have E:l.val≠i.val+1:=fun V=>N (Fin.ext V)
      simp [shift,E]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro k K
    have E:k.val≠i.val+1:=fun V=>h (V ▸ k.isLt)
    simp [shift,E]

theorem row_difference_actual (H:Matrix (Fin n) (Fin n) R)(i j:Fin n):
    (rowDifference (R:=R) n*H) i j=H i j-
      (if h:i.val+1<n then H ⟨i.val+1,h⟩ j else 0):=by
  rw [rowDifference,sub_mul,one_mul,Matrix.sub_apply,shift_entry]

theorem vacuum_inverse:
    rowDifference n * vacuum n = (1:Matrix (Fin n) (Fin n) R):=by
  ext i j
  rw [row_difference_actual]
  by_cases h:i.val+1<n
  · rw [dif_pos h]
    by_cases X:i=j
    · subst j
      have T:¬ (⟨i.val+1,h⟩:Fin n) ≤ i:=by change ¬i.val+1 ≤ i.val;omega
      simp [vacuum,T]
    · rcases lt_or_gt_of_ne X with T|T
      · have V:(⟨i.val+1,h⟩:Fin n) ≤ j:=by
          change i.val+1 ≤ j.val
          have Z:i.val<j.val:=T
          omega
        simp [vacuum,T.le,V,Matrix.one_apply,X]
      · have V:¬ (⟨i.val+1,h⟩:Fin n) ≤ j:=by
          change ¬i.val+1 ≤ j.val
          have Z:j.val < i.val:=T
          omega
        simp [vacuum,T.not_ge,V,Matrix.one_apply,X]
  · rw [dif_neg h]
    by_cases X:i=j
    · subst j
      simp [vacuum]
    · have T:¬i ≤ j:=by
        intro V
        have E:i.val ≤ j.val:=V
        have F:i.val=j.val:=by omega
        exact X (Fin.ext F)
      simp [vacuum,T,Matrix.one_apply,X]

theorem vacuum_det:
    (vacuum n:Matrix (Fin n) (Fin n) R).det=1:=by
  have U:(vacuum n:Matrix (Fin n) (Fin n) R).IsUpperTriangular:=by
    intro i j H
    change j < i at H
    simp [vacuum,H.not_ge]
  rw [det_of_isUpperTriangular U]
  simp [vacuum]

theorem row_difference_det:
    (rowDifference n:Matrix (Fin n) (Fin n) R).det=1:=by
  have E:=congrArg Matrix.det (vacuum_inverse (R:=R) (n:=n))
  simpa [Matrix.det_mul,vacuum_det] using E

/-- An actual algebraic determinant identity for each cutoff.
Taking n to infinity requires a separate analysis of the H entries;
in particular the last row here is not an infinite-row difference. -/
theorem physical_finite_cutoff (H:Matrix (Fin n) (Fin n) R):
    (vacuum n+H).det=(1+rowDifference n*H).det:=by
  have E:(rowDifference n)*(vacuum n+H)=1+rowDifference n*H:=by
    rw [mul_add,vacuum_inverse]
  have D:=congrArg Matrix.det E
  simpa [Matrix.det_mul,row_difference_det] using D

theorem last_row_exact {m:ℕ}
    (H:Matrix (Fin (m+1)) (Fin (m+1)) R)(j:Fin (m+1)):
    (rowDifference (R:=R) (m+1)*H) (Fin.last m) j=H (Fin.last m) j:=by
  rw [row_difference_actual]
  simp

#print axioms physical_finite_cutoff
#print axioms last_row_exact
end AdS5CFT4.Perturbative.KonishiSOv
