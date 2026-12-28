import AdS5CFT4.Perturbative.SL2FullRTTLocal

/-! Actual coefficients, not asserted independence of distinct sites. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open MvPolynomial Complex Matrix

def coeffA {n:ℕ}(i:Fin n)(a b:Fin 2):P n:=
    if a=0 then if b=0 then X i else -1 else if b=0 then X i^2 else -X i
def coeffB {n:ℕ}(i:Fin n)(a b:Fin 2):P n:=
    if a=0 then if b=0 then C (1/2) else 0 else if b=0 then X i else -C (1/2)

theorem firstOrder_neg {n:ℕ}(i:Fin n)(a b:P n):
    firstOrder i (-a) (-b)= -firstOrder i a b:=by
  apply LinearMap.ext
  intro f
  simp [firstOrder_apply,neg_mul,neg_add_rev]
  ring

theorem J_coeff {n:ℕ}(i:Fin n)(a b:Fin 2):
    J i a b=firstOrder i (coeffA i a b) (coeffB i a b):=by
  fin_cases a <;> fin_cases b <;> simp [J,jp,jm,j0,coeffA,coeffB,firstOrder_neg]

theorem coeff_distinct {n:ℕ}{i j:Fin n}(h:i≠j)(a b:Fin 2):
    pderiv i (coeffA j a b)=0 ∧ pderiv i (coeffB j a b)=0:=by
  fin_cases a <;> fin_cases b <;>
    simp [coeffA,coeffB,pderiv_X_of_ne h.symm,pderiv_pow]

theorem actual_J_distinct {n:ℕ}{i j:Fin n}(h:i≠j)(a b c d:Fin 2):
    Commute (J i a b) (J j c d):=by
  rw [J_coeff,J_coeff]
  exact firstOrder_distinct_commute _ _ _ _ (coeff_distinct h c d).1
    (coeff_distinct h c d).2 (coeff_distinct h.symm a b).1 (coeff_distinct h.symm a b).2

theorem actual_Lax_distinct {n:ℕ}{i j:Fin n}(h:i≠j)(u v:ℂ)(a b c d:Fin 2):
    Commute (Lax i u a b) (Lax j v c d):=by
  have E : bracket (J i a b) (J j c d)=0:=sub_eq_zero.mpr (actual_J_distinct h a b c d).eq
  apply sub_eq_zero.mp
  change bracket (Lax i u a b) (Lax j v c d)=0
  unfold Lax
  rw [shifted_bracket,E,neg_zero]

#print axioms actual_J_distinct
#print axioms actual_Lax_distinct
end AdS5CFT4.Perturbative.SL2.FullRTT
