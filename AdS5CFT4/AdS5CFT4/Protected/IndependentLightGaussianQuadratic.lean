import AdS5CFT4.Protected.IndependentLightGaussianLinear
/-! Literal second holomorphic Gaussian entry moment, including
the doubly occupied same entry. Independent of the old Wick
derivative/creation closure after recovery. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open Finset MeasureTheory Gaussian
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def pairExp(a b:ι):ι→₀ℕ:=Finsupp.single a 1+Finsupp.single b 1

lemma pair_wave(a b:ι)(x:ι→ℂ):wave (pairExp a b) x=x a*x b:=by
 unfold pairExp wave
 simp only [Finsupp.add_apply,pow_add,prod_mul_distrib]
 rw [←single_wave a x,←single_wave b x]
 rfl

lemma pair_occ(a b c:ι):pairExp a b c=(if c=a then 1 else 0)+(if c=b then 1 else 0):=by
 simp [pairExp,Finsupp.single_apply]

lemma pair_eq(a b c d:ι):pairExp a b=pairExp c d ↔ (a=c∧b=d)∨(a=d∧b=c):=by
 constructor
 · intro H
   have A:=congrArg (fun f:ι→₀ℕ=>f a) H
   simp only [pair_occ,if_pos rfl] at A
   have h:a=c∨a=d:=by by_contra! E;simp [E.1,E.2] at A
   rcases h with rfl|rfl
   · left;refine ⟨rfl,?_⟩
     unfold pairExp at H
     have K:=add_left_cancel H
     have E:=congrArg (fun f:ι→₀ℕ=>f b) K
     by_contra q;simp [Finsupp.single_apply,q] at E
   · right;refine ⟨rfl,?_⟩
     unfold pairExp at H
     rw [add_comm (Finsupp.single c 1)] at H
     have K:=add_left_cancel H
     have E:=congrArg (fun f:ι→₀ℕ=>f b) K
     by_contra q;simp [Finsupp.single_apply,q] at E
 · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [pairExp,add_comm]

lemma pair_weight(a b:ι):Gaussian.multiplicity (pairExp a b)=if a=b then 2 else 1:=by
 unfold Gaussian.multiplicity
 simp_rw [pair_occ]
 by_cases h:a=b
 · subst b
   simp only [if_pos rfl]
   rw [prod_eq_single a]
   · norm_num
   · intro i _ hi;simp [hi]
   · simp
 · rw [if_neg h]
   apply prod_eq_one;intro i _
   by_cases ia:i=a <;>by_cases ib:i=b <;>simp_all

theorem quadratic_entry_pair(a b c d:ι):
 Integrable (fun x:ι→ℂ=>conj (x a*x b)*(x c*x d)) (ensemble ι) ∧
 (∫x:ι→ℂ,conj (x a*x b)*(x c*x d) ∂ensemble ι)=
 (if a=c∧b=d then 1 else 0)+(if a=d∧b=c then 1 else 0):=by
 refine ⟨?_,?_⟩
 · simpa only [pair_wave] using integrable_wave (pairExp a b) (pairExp c d)
 · have H:=wave_moment (pairExp a b) (pairExp c d)
   simp only [pair_wave,pair_eq,pair_weight] at H
   rw [H]
   by_cases p:a=c∧b=d <;>by_cases q:a=d∧b=c
   · have z:a=b:=p.1.trans q.2.symm
     simp only [if_pos p,if_pos q,if_pos z,if_pos (Or.inl p : (a=c∧b=d)∨(a=d∧b=c))]
     norm_num
   · have z:a≠b:=by intro h;apply q;exact ⟨h.trans p.2,h.symm.trans p.1⟩
     simp only [if_pos p,if_neg q,if_neg z,if_pos (Or.inl p : (a=c∧b=d)∨(a=d∧b=c))]
     norm_num
   · have z:a≠b:=by intro h;apply p;exact ⟨h.trans q.2,h.symm.trans q.1⟩
     simp only [if_neg p,if_pos q,if_neg z,if_pos (Or.inr q : (a=c∧b=d)∨(a=d∧b=c))]
     norm_num
   · simp [p,q]

#print axioms quadratic_entry_pair
end AdS5CFT4.Protected.IndependentLight
