import AdS5CFT4.Localization.BPSTBerezin
import Mathlib.Data.Fintype.Perm
/-! # True finite fermion Gaussian coefficient
The top coefficient of exp(Σᵢ ν̄ᵢ Aᵢⱼνⱼ) in the barred/unbarred
orientation is its mth Taylor term. Sum over *all* index words, including
the repeated ones; both exterior pairings are evaluated before counting. -/
open Matrix Equiv
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.InstantonFermionicGaussian
open BPSTBerezin
variable {m:ℕ}
abbrev Mat (m:ℕ):=Matrix (Fin m) (Fin m) ℂ
def term (A:Mat m) (w:Fin m→Fin m) : ℂ :=
  top ((1:Mat m).submatrix w id)*top (A.submatrix w id)
def gaussian (A:Mat m) : ℂ := (∑ w:Fin m→Fin m,term A w)/(m.factorial:ℂ)
private def eqv : {f:Fin m→Fin m // Function.Bijective f}≃Equiv.Perm (Fin m) where
  toFun f:=Equiv.ofBijective f.val f.property
  invFun e:=⟨e,e.bijective⟩
  left_inv _:=rfl
  right_inv _:=by ext;rfl
theorem repeat_zero (A:Mat m) {w:Fin m→Fin m} (b:¬Function.Injective w) : term A w=0 := by
  unfold Function.Injective at b;push Not at b
  obtain ⟨i,j,h,ne⟩:=b
  rw [term,exterior_top,Matrix.det_zero_of_row_eq ne (show ((1:Mat m).submatrix w id) i=((1:Mat m).submatrix w id) j by funext k;change (1:Mat m) (w i) k=(1:Mat m) (w j) k;rw [h]),zero_mul]
theorem unique_term (A:Mat m) (p:Equiv.Perm (Fin m)) : term A p=A.det := by
  rw [term,exterior_top,exterior_top,Matrix.det_permute,Matrix.det_permute,Matrix.det_one,mul_one,←mul_assoc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;> simp [h]
theorem determinant (A:Mat m) : gaussian A=A.det := by
  classical
  have wval (w:Fin m→Fin m):term A w=if Function.Bijective w then A.det else 0 := by
    split_ifs with e
    · exact unique_term A (Equiv.ofBijective w e)
    · exact repeat_zero A (fun I↦e (Finite.injective_iff_bijective.mp I))
  have C : (Finset.univ.filter (Function.Bijective : (Fin m→Fin m)→Prop)).card = m.factorial := by
    rw [←Fintype.card_subtype,Fintype.card_congr (eqv (m:=m)),Fintype.card_perm,Fintype.card_fin]
  unfold gaussian;simp_rw [wval];rw [←Finset.sum_filter,Finset.sum_const,C,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
#print axioms determinant
end AdS5CFT4.Localization.InstantonFermionicGaussian

