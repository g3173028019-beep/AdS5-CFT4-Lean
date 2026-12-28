import AdS5CFT4.Perturbative.PlanarReduction

/-! # Leibniz cross terms and exact joining for arbitrary trace products -/
namespace AdS5CFT4.Perturbative
open Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

noncomputable def grad (f : Bool) (p : Pol ι R) : Mat ι (Pol ι R) :=
  fun i j => part f i j p

/-- Each cyclic gradient is the (multiplicity-weighted) matrix of open trace words. -/
theorem grad_obs (f : Bool) (w : Word) :
    grad f (obs w : Pol ι R) = ((cuts f w).map fun c => word (c.2++c.1)).sum := by
  apply Matrix.ext
  intro a b
  simp only [grad, part_obs, entry_list]

theorem part_add' (f : Bool) (i j : ι) (p q : Pol ι R) :
    part f i j (p+q) = part f i j p + part f i j q := by simp [part]

theorem part_sub' (f : Bool) (i j : ι) (p q : Pol ι R) :
    part f i j (p-q) = part f i j p - part f i j q := by simp [part]

/-- Second-order product rule. The commutators are the cross-trace joins, not
derivatives acting on the output fields. -/
theorem derivativeComm_product (p q : Pol ι R) :
    derivativeComm (p*q) = q • derivativeComm p + p • derivativeComm q +
      (comm (grad false p) (grad true q) + comm (grad false q) (grad true p)) := by
  apply Matrix.ext
  intro i k
  simp only [derivativeComm, part_mul, part_add', Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, comm, Matrix.sub_apply, Matrix.mul_apply, grad, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- On a product, in addition to the actions on each factor, one obtains the
two *oriented* matrix joins of their respective gradients. This recurses over
any number of traces; no orthogonality assumption about finite-N words. -/
theorem oneLoop_product (p q : Pol ι R) :
    oneLoop (p*q) = q * oneLoop p + p * oneLoop q -
      (comm (letter false) (letter true) *
        (comm (grad false p) (grad true q) + comm (grad false q) (grad true p))).trace := by
  simp only [oneLoop, derivativeComm_product, mul_add, Matrix.trace_add, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  ring

theorem oneLoop_add (p q : Pol ι R) : oneLoop (p+q) = oneLoop p + oneLoop q := by
  have H : derivativeComm (p+q) = derivativeComm p + derivativeComm q := by
    apply Matrix.ext
    intro a b
    simp only [derivativeComm, part_add', Matrix.add_apply, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp [oneLoop, H, mul_add]
  ring

theorem oneLoop_sub (p q : Pol ι R) : oneLoop (p-q) = oneLoop p - oneLoop q := by
  have H : derivativeComm (p-q) = derivativeComm p - derivativeComm q := by
    apply Matrix.ext
    intro a b
    simp only [derivativeComm, part_sub', Matrix.sub_apply, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp [oneLoop, H, mul_sub]
  ring

end AdS5CFT4.Perturbative
#print axioms AdS5CFT4.Perturbative.oneLoop_product
