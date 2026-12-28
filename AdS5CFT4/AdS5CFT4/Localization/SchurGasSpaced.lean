import AdS5CFT4.Localization.SchurGasHotPauli
/-! Actual fixed-rank Schur occupations with no adjacent integer
orbitals, not just no equal orbitals. This genuine subpartition
will squeeze the exterior-character insertion in the hot limit. -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
variable {n:ℕ}

def spaced(a:Fin n→ℤ):Prop:=Function.Injective a∧∀i j,a i+1≠a j
instance spacedDec(a:Fin n→ℤ):Decidable (spaced a):=by unfold spaced;infer_instance
def blocked(a:Fin n→ℤ):Finset ℤ:=
  (univ.image a∪univ.image (fun i=>a i+1))∪univ.image (fun i=>a i-1)
def spacedOccupation(r:ℝ)(a:Fin n→ℤ):ℝ:=if spaced a then occupation r a else 0
def spacedPartition(n:ℕ)(r:ℝ):ℝ:=∑'a:Fin n→ℤ,spacedOccupation r a

theorem blocked_iff(a:Fin n→ℤ)(p:ℤ):
    p∉blocked a ↔ ∀i,p≠a i∧p≠a i+1∧p+1≠a i:=by
  constructor
  · intro H i
    have E₁:a i∈blocked a:=by simp [blocked]
    have E₂:a i+1∈blocked a:=by
      apply mem_union_left
      apply mem_union_right
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have E₃:a i-1∈blocked a:=by
      apply mem_union_right
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    refine ⟨fun e=>H (e.symm ▸ E₁),fun e=>H (e.symm ▸ E₂),fun e=>?_⟩
    exact H (show p∈blocked a by rwa [show p=a i-1 by omega])
  · intro H P
    simp only [blocked,mem_union,mem_image,mem_univ,true_and] at P
    rcases P with (⟨i,E⟩|⟨i,E⟩)|⟨i,E⟩
    · exact (H i).1 E.symm
    · exact (H i).2.1 E.symm
    · exact (H i).2.2 (by omega)

theorem blocked_card(a:Fin n→ℤ):(blocked a).card≤3*n:=by
  unfold blocked
  have E(f:Fin n→ℤ):(univ.image f).card≤n:=card_image_le.trans_eq (by simp)
  have H:=card_union_le (univ.image a∪univ.image (fun i=>a i+1))
    (univ.image (fun i=>a i-1))
  have J:=card_union_le (univ.image a) (univ.image (fun i=>a i+1))
  have A:=E a
  have B:=E (fun i=>a i+1)
  have C:=E (fun i=>a i-1)
  omega

theorem spaced_cons(a:Fin n→ℤ)(p:ℤ):
    spaced (Fin.cons p a)↔spaced a∧p∉blocked a:=by
  rw [blocked_iff]
  unfold spaced
  rw [Fin.cons_injective_iff]
  constructor
  · rintro ⟨⟨hn,A⟩,B⟩
    refine ⟨⟨A,?_⟩,?_⟩
    · intro i j
      simpa using B i.succ j.succ
    · intro i
      have H₁:p≠a i:=fun E=>hn ⟨i,E.symm⟩
      have H₂:p≠a i+1:=by
        have J:=B i.succ 0
        simpa [ne_comm] using J
      have H₃:p+1≠a i:=by simpa using B 0 i.succ
      exact ⟨H₁,H₂,H₃⟩
  · rintro ⟨⟨A,B⟩,H⟩
    refine ⟨⟨?_,A⟩,?_⟩
    · rintro ⟨i,E⟩
      exact (H i).1 E.symm
    · intro i j
      refine Fin.cases ?_ (fun i=>?_) i
      · refine Fin.cases ?_ (fun j=>?_) j
        · simp
        · simpa using (H j).2.2
      · refine Fin.cases ?_ (fun j=>?_) j
        · simpa [ne_comm] using (H i).2.1
        · simpa using B i j

def spacedVacant(r:ℝ)(a:Fin n→ℤ)(p:ℤ):ℝ:=
  if p∈blocked a then 0 else lambda r p

theorem spaced_conservation(r:ℝ)(a:Fin n→ℤ)(p:ℤ):
    spacedOccupation r (Fin.cons p a)=spacedOccupation r a*spacedVacant r a p:=by
  unfold spacedOccupation spacedVacant
  simp only [spaced_cons]
  by_cases A:spaced a
  · by_cases H:p∈blocked a
    · simp [A,H]
    · have J:p∉usedModes a:=by
        intro E
        exact H (mem_union_left _ (mem_union_left _ E))
      simp [A,H,cons_read,vacantWeight,J]
  · simp [A]

theorem spaced_nonneg_bound{r:ℝ}(R:0<r)(a:Fin n→ℤ):
    0 ≤ spacedOccupation r a∧spacedOccupation r a ≤ occupation r a:=by
  unfold spacedOccupation
  split <;>simp [occupation_nonneg R a]

theorem spaced_summable(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Summable (spacedOccupation r : (Fin n→ℤ)→ℝ):=
  Summable.of_nonneg_of_le (fun a=>(spaced_nonneg_bound R a).1)
    (fun a=>(spaced_nonneg_bound R a).2) (occupation_summable n R R1)

theorem spaced_vacant_sum{r:ℝ}(R:0<r)(R1:r<1)(a:Fin n→ℤ):
    (∑'p,spacedVacant r a p)=total r-∑p∈blocked a,lambda r p:=by
  let blockedWeight (p:ℤ):ℝ:=if p∈blocked a then lambda r p else 0
  have S:Summable (spacedVacant r a):=by
    apply Summable.of_nonneg_of_le _ _ (weight_summable R R1)
    · intro p;unfold spacedVacant;split_ifs <;>simp [(positive R p).le]
    · intro p;unfold spacedVacant;split_ifs <;>simp [(positive R p).le]
  have T:Summable blockedWeight:=by
    apply Summable.of_nonneg_of_le _ _ (weight_summable R R1)
    · intro p;unfold blockedWeight;split_ifs <;>simp [(positive R p).le]
    · intro p;unfold blockedWeight;split_ifs <;>simp [(positive R p).le]
  have J(p:ℤ):spacedVacant r a p+blockedWeight p=lambda r p:=by
    unfold spacedVacant blockedWeight
    split_ifs <;>simp
  have U:(∑'p,blockedWeight p)=∑p∈blocked a,lambda r p:=by
    rw [tsum_eq_sum (s:=blocked a) (fun p H=>by simp [blockedWeight,H])]
    apply sum_congr rfl;intro p H;simp [blockedWeight,H]
  have E:=S.tsum_add T
  simp_rw [J] at E
  rw [U] at E
  change total r=_ at E
  linarith

theorem blocked_weight_le{r:ℝ}(R:0<r)(a:Fin n→ℤ):
    0≤∑p∈blocked a,lambda r p ∧ ∑p∈blocked a,lambda r p≤3*(n:ℝ)/2:=by
  refine ⟨sum_nonneg (fun p _=>(positive R p).le),?_⟩
  calc
    _≤∑p∈blocked a,(1/2:ℝ):=sum_le_sum (fun p _=>half_bound R p)
    _=(blocked a).card/2:=by simp [nsmul_eq_mul,div_eq_mul_inv]
    _≤_:=by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast blocked_card a

#print axioms spaced_cons
#print axioms spaced_conservation
#print axioms spaced_vacant_sum
end AdS5CFT4.Localization.SchurGas
