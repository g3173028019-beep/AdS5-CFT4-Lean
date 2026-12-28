import AdS5CFT4.SUSY.FullMixedFlavorDensity
import AdS5CFT4.SUSY.FullMixedCharge
/-! The actual graded two-letter elementary coproduct matrix.
Its ordinary commutator with the parity-even density has
exactly the four source variations proved on Fock, including
the dual incoming signs. This is the precise criterion for
one-loop finite-color symmetry under a linear letter generator. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def pairGen1 {K L:ℕ} (a b:Label K L) (u v:LPair K L) : ℂ :=
  if v.1=b ∧ u=(a,v.2) then 1 else 0
def pairGen2 {K L:ℕ} (a b:Label K L) (u v:LPair K L) : ℂ :=
  if v.2=b ∧ u=(v.1,a) then legSign a b v.1 else 0
def pairGen {K L:ℕ} (a b:Label K L) (u v:LPair K L) : ℂ :=
  pairGen1 a b u v+pairGen2 a b u v

/-- The new explicit row/column read convention is the very same
old actual pairRep, now reused rather than counted as new. -/
theorem pairGen_is_pairRep {K L:ℕ} (a b:Label K L) (u v:LPair K L) :
    pairGen a b u v=pairRep a b u v := by
  unfold pairGen pairGen1 pairGen2 pairRep
  simp only [show b=v.1 ↔ v.1=b from eq_comm,show b=v.2 ↔ v.2=b from eq_comm,
    mul_ite,mul_one,mul_zero,legSign]

lemma pairGen_row1 {K L:ℕ} (a b:Label K L) (h:LPair K L→LPair K L→ℂ) (u v:LPair K L) :
    (∑w:LPair K L,pairGen1 a b u w*h w v)=if a=u.1 then h (b,u.2) v else 0 := by
  rw [sum_eq_single (b,u.2)]
  · by_cases E:a=u.1
    · have H:u=(a,u.2) := Prod.ext E.symm rfl
      simp only [pairGen1,eq_self,true_and,if_pos H,if_pos E,one_mul]
    · have H:u≠(a,u.2) := fun h=>E (congrArg Prod.fst h).symm
      simp only [pairGen1,eq_self,true_and,if_neg H,if_neg E,zero_mul]
  · intro w _ H
    have E:¬(w.1=b ∧ u=(a,w.2)) := fun e=>H (Prod.ext e.1 (congrArg Prod.snd e.2).symm)
    simp [pairGen1,E]
  · simp

lemma pairGen_row2 {K L:ℕ} (a b:Label K L) (h:LPair K L→LPair K L→ℂ) (u v:LPair K L) :
    (∑w:LPair K L,pairGen2 a b u w*h w v)=
      if a=u.2 then legSign a b u.1*h (u.1,b) v else 0 := by
  rw [sum_eq_single (u.1,b)]
  · by_cases E:a=u.2
    · have H:u=(u.1,a) := Prod.ext rfl E.symm
      simp only [pairGen2,eq_self,true_and,if_pos H,if_pos E]
    · have H:u≠(u.1,a) := fun h=>E (congrArg Prod.snd h).symm
      simp only [pairGen2,eq_self,true_and,if_neg H,if_neg E,zero_mul]
  · intro w _ H
    have E:¬(w.2=b ∧ u=(w.1,a)) := fun e=>H (Prod.ext (congrArg Prod.fst e.2).symm e.1)
    simp [pairGen2,E]
  · simp

lemma pairGen_col1 {K L:ℕ} (a b:Label K L) (h:LPair K L→LPair K L→ℂ) (u v:LPair K L) :
    (∑w:LPair K L,h u w*pairGen1 a b w v)=if b=v.1 then h u (a,v.2) else 0 := by
  rw [sum_eq_single (a,v.2)]
  · by_cases E:b=v.1
    · simp [pairGen1,E]
    · simp [pairGen1,E,Ne.symm E]
  · intro w _ H
    simp [pairGen1,H]
  · simp

lemma pairGen_col2 {K L:ℕ} (a b:Label K L) (h:LPair K L→LPair K L→ℂ) (u v:LPair K L) :
    (∑w:LPair K L,h u w*pairGen2 a b w v)=
      if b=v.2 then legSign a b v.1*h u (v.1,a) else 0 := by
  rw [sum_eq_single (v.1,a)]
  · by_cases E:b=v.2
    · simp [pairGen2,E,mul_comm]
    · simp [pairGen2,E,Ne.symm E]
  · intro w _ H
    simp [pairGen2,H]
  · simp

theorem actual_pair_density_comm {K L:ℕ} (a b:Label K L) (h:LPair K L→LPair K L→ℂ)
    (u v:LPair K L) :
    densityVariation a b h u v=
      (∑w:LPair K L,pairGen a b u w*h w v)-(∑w:LPair K L,h u w*pairGen a b w v) := by
  simp only [pairGen,add_mul,mul_add,sum_add_distrib,pairGen_row1,pairGen_row2,pairGen_col1,pairGen_col2,densityVariation]
  ring

#print axioms actual_pair_density_comm
end AdS5CFT4.SUSY.FullMixed
