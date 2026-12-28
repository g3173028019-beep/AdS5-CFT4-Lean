import AdS5CFT4.Localization.SchurGasSpectrum
import AdS5CFT4.Localization.WallAndreief
/-! # Actual mixed Slater inner product of Schur circle fermions
Arbitrary integer mode assignments on the genuine circle measure.
Reuse only the finite determinant permutation contraction from
WallAndreief, not the wall physical measure or matrix weights.
A missing orbital gives a literal zero row in the mixed overlap.
-/
noncomputable section
open Complex Matrix Finset MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas
def slater{n:ℕ}(a:Fin n→ℤ)(x:Fin n→ℝ):ℂ:=
  (Matrix.of (fun i j↦orbit (a j) (x i))).det
abbrev sign{n:ℕ}(s:Equiv.Perm (Fin n)):ℂ:=WallAndreief.eps s
theorem slater_expand{n:ℕ}(a:Fin n→ℤ)(x:Fin n→ℝ):
    slater a x=∑p:Equiv.Perm (Fin n),sign p*∏i,orbit (a (p i)) (x i):=by
  rw [slater,←Matrix.det_transpose,Matrix.det_apply'];rfl
theorem slater_columns{n:ℕ}(a:Fin n→ℤ)(x:Fin n→ℝ):
    slater a x=∑p:Equiv.Perm (Fin n),sign p*∏i,orbit (a i) (x (p i)):=by
  rw [slater,Matrix.det_apply'];rfl
theorem conj_slater_expand{n:ℕ}(a:Fin n→ℤ)(x:Fin n→ℝ):
    conj (slater a x)=∑p:Equiv.Perm (Fin n),sign p*∏i,conj (orbit (a (p i)) (x i)):=by
  rw [slater_expand];simp only [map_sum,map_mul,map_prod,sign,WallAndreief.eps,map_intCast]

def slaterTerm{n:ℕ}(a b:Fin n→ℤ)(p q:Equiv.Perm (Fin n))(x:Fin n→ℝ):ℂ:=
  sign p*sign q*∏i,orbit (a (q i)) (x i)*conj (orbit (b (p i)) (x i))
theorem mixed_expand{n:ℕ}(a b:Fin n→ℤ)(x:Fin n→ℝ):
    slater a x*conj (slater b x)=∑p:Equiv.Perm (Fin n),∑q:Equiv.Perm (Fin n),slaterTerm a b p q x:=by
  rw [mul_comm,conj_slater_expand,slater_expand]
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  unfold slaterTerm
  simp only [prod_mul_distrib];ring
theorem slaterTerm_i{n:ℕ}(a b:Fin n→ℤ)(p q:Equiv.Perm (Fin n)):
    Integrable (slaterTerm a b p q) (angles n):=
  (Integrable.fintype_prod (μ:=fun _:Fin n↦circle)
    (f:=fun i:Fin n↦fun x:ℝ↦orbit (a (q i)) x*conj (orbit (b (p i)) x))
    (fun _↦orbit_mix_i _ _)).const_mul _
def overlap{n:ℕ}(a b:Fin n→ℤ):Matrix (Fin n) (Fin n) ℂ:=
  Matrix.of (fun i j↦if a i=b j then 1 else 0)
theorem slaterTerm_integral{n:ℕ}(a b:Fin n→ℤ)(p q:Equiv.Perm (Fin n)):
    (∫x,slaterTerm a b p q x ∂angles n)=sign p*sign q*∏i,overlap a b (q i) (p i):=by
  unfold slaterTerm
  rw [integral_const_mul]
  congr 1
  have H:=integral_fin_nat_prod_eq_prod (μ:=fun _:Fin n↦circle)
    (fun i:Fin n↦fun x:ℝ↦orbit (a (q i)) x*conj (orbit (b (p i)) x))
  erw [H]
  simp only [orthogonality,overlap,Matrix.of_apply]
theorem mixed_i{n:ℕ}(a b:Fin n→ℤ):
    Integrable (fun x↦slater a x*conj (slater b x)) (angles n):=by
  simp_rw [mixed_expand]
  exact integrable_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦slaterTerm_i a b p q))
theorem actual_mixed{n:ℕ}(a b:Fin n→ℤ):
    (∫x,slater a x*conj (slater b x) ∂angles n)=(n.factorial:ℂ)*(overlap a b).det:=by
  simp_rw [mixed_expand]
  rw [integral_finsetSum _ (fun p _↦integrable_finsetSum _ (fun q _↦slaterTerm_i a b p q))]
  simp_rw [integral_finsetSum _ (fun q _↦slaterTerm_i a b _ q),slaterTerm_integral]
  have E:∀p:Equiv.Perm (Fin n),(∑q,sign p*sign q*∏i,overlap a b (q i) (p i))=(overlap a b).det:=
    fun p↦WallAndreief.row _ _
  simp [E,Fintype.card_perm]
theorem self_overlap{n:ℕ}(a:Fin n→ℤ):
    (overlap a a).det=if Function.Injective a then (1:ℂ) else 0:=by
  classical
  by_cases H:Function.Injective a
  · rw [if_pos H]
    have E:overlap a a=1:=by ext i j;simp [overlap,H.eq_iff,Matrix.one_apply]
    rw [E,Matrix.det_one]
  · rw [if_neg H]
    obtain ⟨i,j,E,N⟩:=Function.not_injective_iff.mp H
    apply Matrix.det_zero_of_row_eq N
    funext k;simp [overlap,E]
theorem missing_orbital{n:ℕ}(a b:Fin n→ℤ)(i:Fin n)(H:∀j,a i≠b j):
    (overlap a b).det=0:=by
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j;simp [overlap,H j]
theorem slater_absent{n:ℕ}(a:Fin n→ℤ)(H:¬Function.Injective a)(x:Fin n→ℝ):slater a x=0:=by
  obtain ⟨i,j,E,N⟩:=Function.not_injective_iff.mp H
  unfold slater
  apply Matrix.det_zero_of_column_eq N
  intro k;simp [E]
#print axioms actual_mixed
#print axioms self_overlap
#print axioms missing_orbital
end AdS5CFT4.Localization.SchurGas
