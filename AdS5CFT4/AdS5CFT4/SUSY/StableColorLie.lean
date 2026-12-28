import AdS5CFT4.SUSY.StableColorSlotAction
import AdS5CFT4.SUSY.StableColorNewton
import AdS5CFT4.SUSY.StableColorGL
/-! Exact finite absorption of the infinitesimal color action:
commutation with all totalSlot(A) already gives commutation with
every tensor power A^⊗m. Newton's identities evaluate in the
commutative subalgebra of the actual independent slot actions. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset MvPolynomial
open scoped Classical BigOperators IsMulCommutative

def slotAlg {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) : Subalgebra ℂ (ColorTensor N m) :=
  Algebra.adjoin ℂ (Set.range (fun i:Fin m=>slotTensor i A))

instance slotAlg_comm {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) : IsMulCommutative (slotAlg (m:=m) A) :=
  Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    by_cases H:i=j
    · subst j;exact Commute.refl _
    · exact slot_distinct_commute i j H A A)

def slotPoint {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (i:Fin m) : slotAlg (m:=m) A :=
  ⟨slotTensor i A,Algebra.subset_adjoin ⟨i,rfl⟩⟩

def evalSlot {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ColorTensor N m :=
  (slotAlg A).val.comp (MvPolynomial.aeval (slotPoint A))

lemma eval_slot_X {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (i:Fin m) :
    evalSlot A (X i)=slotTensor i A := by
  simp [evalSlot,slotPoint]

lemma eval_slot_psum {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (k:ℕ) :
    evalSlot (m:=m) A (psum (Fin m) ℂ k)=totalSlot (A^k) := by
  simp [psum,totalSlot,map_sum,eval_slot_X,slotTensor_pow]

lemma slot_prod_read {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (s:Finset (Fin m)) :
    ((∏ i∈s,slotPoint A i : slotAlg (m:=m) A):ColorTensor N m)=partialTensor A s := by
  induction s using Finset.induction_on with
  | empty=>simp [partial_empty]
  | insert i s hi IH=>rw [prod_insert hi,partial_insert _ _ _ hi];change slotTensor i A * _ = _;rw [IH]

lemma eval_esymm_top {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) :
    evalSlot A (esymm (Fin m) ℂ m)=tensorPower A := by
  have H:powersetCard m (univ:Finset (Fin m))={univ} := by
    simpa using (powersetCard_self (univ:Finset (Fin m)))
  rw [esymm,H,sum_singleton]
  simp only [evalSlot,AlgHom.comp_apply,map_prod,aeval_X]
  rw [←partial_univ A,←slot_prod_read A univ]
  rfl

def centralizesLie {N m:ℕ} (T:ColorTensor N m) : Prop :=
  ∀A:Matrix (Fin N) (Fin N) ℂ,Commute T (totalSlot A)

theorem Lie_implies_all {N m:ℕ} (T:ColorTensor N m) (H:centralizesLie T) :
    centralizesAll T := by
  intro A
  have J:∀p, p∈powerAlg m→Commute T (evalSlot A p) := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx=>
      obtain ⟨k,rfl⟩:=hx
      rw [eval_slot_psum]
      exact H (A^k)
    | algebraMap r=>rw [(evalSlot A).commutes];exact (Algebra.commutes r T).symm
    | add x y _ _ hx hy=>rw [map_add];exact hx.add_right hy
    | mul x y _ _ hx hy=>rw [map_mul];exact hx.mul_right hy
  rw [←eval_esymm_top A]
  exact (J _ (esymm_mem m m)).eq

theorem stable_Lie_centralizer {N m:ℕ} (h:m≤N) (T:ColorTensor N m) (H:centralizesLie T) :
    T=∑π:Equiv.Perm (Fin m),seedCoeff h T π • permMatrix π :=
  stable_centralizer_span h T (Lie_implies_all T H)

#print axioms Lie_implies_all
#print axioms stable_Lie_centralizer
end AdS5CFT4.SUSY.StableColor
