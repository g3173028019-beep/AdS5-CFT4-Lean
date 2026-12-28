import AdS5CFT4.SUSY.FullMixedColorCov
/-! Actual four color routings of the mixed normal-ordered
commutator interaction after the input pair is identified.
The outgoing operator order is preserved (essential for odd
letters); these are scalar matrix-unit contractions only. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Matrix Finset
open SL2Finite (Ix Mat E d br color)
open scoped Classical BigOperators

def cycle4 {N : ℕ} (r s p q : Ix N) : ℂ :=
  if r.2=s.1 ∧ s.2=p.1 ∧ p.2=q.1 ∧ q.2=r.1 then 1 else 0

lemma trace_four_units {N : ℕ} (r s p q : Ix N) :
    trace (((E r : Mat N ℂ)*E s)*E p*E q)=cycle4 r s p q := by
  rcases r with ⟨a,b⟩;rcases s with ⟨c,e⟩;rcases p with ⟨f,g⟩;rcases q with ⟨h,i⟩
  rw [mul_units]
  by_cases H:b=c
  · rw [if_pos H,mul_units]
    by_cases I:e=f
    · rw [if_pos I,mul_units]
      by_cases J:g=h
      · rw [if_pos J]
        by_cases K:i=a
        · subst i
          simp [cycle4,H,I,J,E]
        · rw [show trace (E (a,i):Mat N ℂ)=0 from Matrix.trace_single_eq_of_ne a i 1 (Ne.symm K)]
          simp [cycle4,H,I,J,K]
      · rw [if_neg J]
        simp [cycle4,H,I,J]
    · rw [if_neg I]
      simp [cycle4,H,I]
  · rw [if_neg H]
    simp [cycle4,H]

theorem color_four {N : ℕ} (r s p q : Ix N) :
    color r s p q = cycle4 r (d p) s (d q) - cycle4 r (d p) (d q) s -
      (cycle4 (d p) r s (d q) - cycle4 (d p) r (d q) s) := by
  unfold color br
  simp only [sub_mul,mul_sub,Matrix.trace_sub,←mul_assoc,trace_four_units]
  ring

/-- Paired output color sum, for an arbitrary ordered product
readout, including noncommutative actual Fock endomorphisms. -/
theorem measured_color_cut {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : Ix N→Ix N→W) (i j k l : Fin N) :
    (∑ r : Ix N,∑ s : Ix N,color r s (i,j) (k,l) • F r s) =
      F (k,j) (i,l) + F (i,l) (k,j) -
      (if i=l then ∑ x : Fin N,F (x,j) (k,x) else 0) -
      (if k=j then ∑ x : Fin N,F (i,x) (x,l) else 0) := by
  have H₁ (r s : Ix N) : cycle4 r (j,i) s (l,k) =
      if r=(k,j)∧s=(i,l) then 1 else 0 := by
    rcases r with ⟨a,b⟩;rcases s with ⟨c,e⟩
    simp only [cycle4,Prod.mk.injEq]
    congr 1
    simp [and_assoc,and_comm,and_left_comm,eq_comm]
  have H₂ (r s : Ix N) : cycle4 r (j,i) (l,k) s =
      if i=l∧r.2=j∧s=(k,r.1) then 1 else 0 := by
    rcases r with ⟨a,b⟩;rcases s with ⟨c,e⟩
    simp only [cycle4,Prod.mk.injEq]
    congr 1
    simp [and_assoc,and_comm,and_left_comm,eq_comm]
  have H₃ (r s : Ix N) : cycle4 (j,i) r s (l,k) =
      if k=j∧r.1=i∧s=(r.2,l) then 1 else 0 := by
    rcases r with ⟨a,b⟩;rcases s with ⟨c,e⟩
    simp only [cycle4,Prod.mk.injEq]
    congr 1
    simp [and_assoc,and_comm,and_left_comm,eq_comm]
  have H₄ (r s : Ix N) : cycle4 (j,i) r (l,k) s =
      if r=(i,l)∧s=(k,j) then 1 else 0 := by
    rcases r with ⟨a,b⟩;rcases s with ⟨c,e⟩
    simp only [cycle4,Prod.mk.injEq]
    congr 1
    simp [and_assoc,and_comm,and_left_comm,eq_comm]
  simp_rw [color_four,d,H₁,H₂,H₃,H₄,sub_smul,sum_sub_distrib]
  simp only [ite_smul,one_smul,zero_smul,ite_and]
  try simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  try simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  -- two possible coincident input-color routings.
  by_cases H:i=l <;> by_cases J:k=j <;>
    simp [H,J,Fintype.sum_prod_type,Finset.sum_ite_eq',Finset.sum_ite_eq] <;> abel

#print axioms color_four
#print axioms measured_color_cut
end AdS5CFT4.SUSY.FullMixed
