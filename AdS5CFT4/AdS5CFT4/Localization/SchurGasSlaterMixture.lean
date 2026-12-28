import AdS5CFT4.Localization.SchurGasFinite
import AdS5CFT4.Localization.SchurGasSlater
/-! # Actual finite-kernel Slater mixture before integrating
The original determinant expands by mode assignments; averaging
over all permutations of assignments produces exactly the
Slater/conjugate Slater product with factor 1/N!, not merely an
equality of uninserted determinant integrals. This is needed for
the independent holonomy-trace insertion.
-/
noncomputable section
open Complex Matrix Finset
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas
variable {m:Type*} [Fintype m] [DecidableEq m] {n:ℕ}
def diagConj(a:Fin n→ℤ)(x:Fin n→ℝ):ℂ:=∏i,conj (orbit (a i) (x i))
theorem cut_diag_mix(p:m→ℤ)(w:m→ℂ)(x:Fin n→ℝ):
    cutDensity p w x=∑a:Fin n→m,occWeight w a*slater (p∘a) x*diagConj (p∘a) x:=by
  rw [expand_cut,sum_comm]
  apply sum_congr rfl;intro a _
  rw [slater_columns,mul_sum,sum_mul]
  apply sum_congr rfl;intro s _
  simp only [term,occWeight,diagConj,prod_mul_distrib,Function.comp_apply,sign,WallAndreief.eps,eps]
  ring
theorem slater_perm(a:Fin n→ℤ)(x:Fin n→ℝ)(q:Equiv.Perm (Fin n)):
    slater (a∘q) x=sign q*slater a x:=by
  unfold slater
  change ((Matrix.of (fun i j↦orbit (a j) (x i))).submatrix id q).det=_
  rw [Matrix.det_permute']
theorem assignment_perm_sum(p:m→ℤ)(w:m→ℂ)(x:Fin n→ℝ)(q:Equiv.Perm (Fin n)):
    cutDensity p w x=∑a:Fin n→m,occWeight w a*sign q*slater (p∘a) x*
      ∏i,conj (orbit (p (a (q i))) (x i)):=by
  rw [cut_diag_mix]
  let e: (Fin n→m)≃(Fin n→m):=Equiv.arrowCongr q.symm (Equiv.refl m)
  calc
    _ = ∑a:Fin n→m,occWeight w (e a)*slater (p∘e a) x*diagConj (p∘e a) x:=
      (Equiv.sum_comp e (fun a↦occWeight w a*slater (p∘a) x*diagConj (p∘a) x)).symm
    _ = _:=by
      apply sum_congr rfl;intro a _
      have P:e a=a∘q:=rfl
      rw [P,←Function.comp_assoc,slater_perm]
      have E:occWeight w (a∘q)=occWeight w a:=Equiv.prod_comp q (fun i↦w (a i))
      rw [E]
      unfold diagConj
      simp only [Function.comp_apply]
      ring
theorem actual_mixture(p:m→ℤ)(w:m→ℂ)(x:Fin n→ℝ):
    (n.factorial:ℂ)*cutDensity p w x=
      ∑a:Fin n→m,occWeight w a*slater (p∘a) x*conj (slater (p∘a) x):=by
  calc
    _ = ∑q:Equiv.Perm (Fin n),cutDensity p w x:=by simp [Fintype.card_perm,nsmul_eq_mul]
    _ = ∑q:Equiv.Perm (Fin n),∑a:Fin n→m,occWeight w a*sign q*slater (p∘a) x*
        ∏i,conj (orbit (p (a (q i))) (x i)):=by
        apply sum_congr rfl;intro q _
        exact assignment_perm_sum p w x q
    _ = _:=by
      rw [sum_comm]
      apply sum_congr rfl;intro a _
      rw [conj_slater_expand,mul_sum]
      apply sum_congr rfl;intro q _
      simp only [Function.comp_apply]
      ring
#print axioms actual_mixture
end AdS5CFT4.Localization.SchurGas
