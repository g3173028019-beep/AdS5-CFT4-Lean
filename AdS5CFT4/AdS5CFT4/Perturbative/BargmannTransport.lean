import AdS5CFT4.Protected.AdjointGaussian
import AdS4CFT3.D4FluxActualBargmannCreationAdjoint

/-! # Transporting the actual Gaussian creation adjoint

An injective renaming of independent unit Gaussian variables leaves *every*
polynomial inner product invariant: unused directions have factorial 0!=1.
This lets us genuinely reuse the measured 4/3 Cartesian creation adjoint at
arbitrary coordinate labels/ranks, without transporting physical ABJM dynamics. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected Gaussian
open MvPolynomial Finset
open scoped Classical ComplexConjugate
variable {α β : Type*} [Fintype α] [Fintype β]

theorem multiplicity_embed (f : α ↪ β) (d : α →₀ ℕ) :
    Gaussian.multiplicity (d.embDomain f) = Gaussian.multiplicity d := by
  unfold Gaussian.multiplicity
  rw [← Finsupp.prod_fintype (d.embDomain f) (fun _ n => n.factorial) (fun _ => rfl),
    Finsupp.prod_embDomain,Finsupp.prod_fintype _ _ (fun _ => rfl)]

theorem gaussian_rename_isometry (f : α ↪ β) (p q : MvPolynomial α ℂ) :
    Gaussian.inner (rename f p) (rename f q) = Gaussian.inner p q := by
  rw [Gaussian.inner_coeff,Gaussian.inner_coeff,support_rename_of_injective f.injective,
    Finset.sum_image (fun _ _ _ _ h => Finsupp.mapDomain_injective f.injective h)]
  apply Finset.sum_congr rfl
  intro d _
  rw [coeff_rename_mapDomain _ f.injective,coeff_rename_mapDomain _ f.injective,
    ←Finsupp.embDomain_eq_mapDomain f,multiplicity_embed]

/-- Fill unused auxiliary Cartesian slots with independent Gaussian coordinates.
No identification of physical particles or of color rank with the old model. -/
def intoSlots (α : Type*) [Fintype α] : α ↪ AdS4CFT3.D4FluxActualSingleFlavorPhysicalSelection.Slot (Fintype.card α) where
  toFun a := ((Fintype.equivFin α) a,0)
  inj' a b h := (Fintype.equivFin α).injective (congrArg Prod.fst h)

/-- Coordinate multiplication is adjoint to differentiation for the actual
positive product probability distribution, for any finite set of variables. -/
theorem actual_adjoint (i : α) (p q : MvPolynomial α ℂ) :
    Gaussian.inner (X i * p) q = Gaussian.inner p (pderiv i q) := by
  let f := intoSlots α
  rw [←gaussian_rename_isometry f (X i * p) q,←gaussian_rename_isometry f p (pderiv i q),
    map_mul,rename_X,←pderiv_rename f.injective]
  exact AdS4CFT3.D4FluxActualBargmannCreationAdjoint.actual_coordinate_adjoint (f i) _ _

theorem inner_add_left (p q r : MvPolynomial α ℂ) :
    Gaussian.inner (p+q) r = Gaussian.inner p r + Gaussian.inner q r := by
  let f := intoSlots α
  rw [←gaussian_rename_isometry f (p+q) r,←gaussian_rename_isometry f p r,
    ←gaussian_rename_isometry f q r, map_add]
  exact AdS4CFT3.D4FluxActualBargmannGramLinearity.gram_add_left _ _ _

theorem inner_add_right (p q r : MvPolynomial α ℂ) :
    Gaussian.inner p (q+r) = Gaussian.inner p q + Gaussian.inner p r := by
  let f := intoSlots α
  rw [←gaussian_rename_isometry f p (q+r),←gaussian_rename_isometry f p q,
    ←gaussian_rename_isometry f p r, map_add]
  exact AdS4CFT3.D4FluxActualBargmannGramLinearity.gram_add_right _ _ _

theorem inner_sub_left (p q r : MvPolynomial α ℂ) :
    Gaussian.inner (p-q) r = Gaussian.inner p r - Gaussian.inner q r := by
  apply eq_sub_iff_add_eq.mpr
  rw [←inner_add_left, sub_add_cancel]

theorem inner_sub_right (p q r : MvPolynomial α ℂ) :
    Gaussian.inner p (q-r) = Gaussian.inner p q - Gaussian.inner p r := by
  apply eq_sub_iff_add_eq.mpr
  rw [←inner_add_right, sub_add_cancel]

theorem inner_sum_left {γ : Type*} (s : Finset γ) (F : γ → MvPolynomial α ℂ) (G : MvPolynomial α ℂ) :
    Gaussian.inner (∑ i ∈ s,F i) G = ∑ i ∈ s, Gaussian.inner (F i) G := by
  induction s using Finset.induction with
  | empty => simp [Gaussian.inner_coeff]
  | insert x s hx ih => simp [hx,inner_add_left,ih]

theorem inner_sum_right {γ : Type*} (s : Finset γ) (F : MvPolynomial α ℂ) (G : γ → MvPolynomial α ℂ) :
    Gaussian.inner F (∑ i ∈ s,G i) = ∑ i ∈ s, Gaussian.inner F (G i) := by
  induction s using Finset.induction with
  | empty => simp [Gaussian.inner_coeff]
  | insert x s hx ih => simp [hx,inner_add_right,ih]

theorem inner_conj (p q : MvPolynomial α ℂ) :
    conj (Gaussian.inner p q) = Gaussian.inner q p := by
  unfold Gaussian.inner
  rw [←integral_conj]
  congr 1
  funext x
  simp [mul_comm]

end AdS5CFT4.Perturbative.BargmannTransport
#print axioms AdS5CFT4.Perturbative.BargmannTransport.actual_adjoint
