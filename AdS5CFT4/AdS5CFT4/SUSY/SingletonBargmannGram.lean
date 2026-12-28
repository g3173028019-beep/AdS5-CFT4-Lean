import AdS5CFT4.SUSY.SingletonNumberBasis

/-! Positive Bargmann Gram form on the actual unrestricted
algebraic singleton module, with the factorial bosonic
occupation normalization and the standard exterior basis
normalization. The finite sum is over the actual support
of the given vector, not a selected occupation cutoff. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

def gramWeight(t:Occupation):ℝ:=∏ i:BI,((t.1 i).factorial:ℝ)

lemma weight_pos(t:Occupation):0<gramWeight t:=by
 unfold gramWeight
 exact prod_pos (fun i _=>by positivity)

def gram(u v:Fock):ℂ:=
 ∑ t∈(basis.repr u).support,
   (gramWeight t:ℂ)*star (basis.repr u t)*basis.repr v t

theorem gram_self(u:Fock):
 (gram u u).re=∑ t∈(basis.repr u).support,
   gramWeight t*Complex.normSq (basis.repr u t):=by
 unfold gram
 rw [Complex.re_sum]
 apply sum_congr rfl
 intro t _
 rw [mul_assoc,Complex.star_def,←Complex.normSq_eq_conj_mul_self]
 simp

theorem gram_nonneg(u:Fock):0≤(gram u u).re:=by
 rw [gram_self]
 exact sum_nonneg (fun t _=>mul_nonneg (weight_pos t).le (Complex.normSq_nonneg _))

theorem gram_positive(u:Fock)(h:u≠0):0<(gram u u).re:=by
 rw [gram_self]
 have B:basis.repr u≠0:=by
  intro H;apply h;apply basis.repr.injective;simpa using H
 obtain ⟨t,ht⟩:∃t,t∈(basis.repr u).support:=
  Finset.nonempty_iff_ne_empty.mpr (by simpa [Finsupp.support_eq_empty] using B)
 have c0:basis.repr u t≠0:=Finsupp.mem_support_iff.mp ht
 exact lt_of_lt_of_le
   (mul_pos (weight_pos t) (Complex.normSq_pos.mpr c0))
   (Finset.single_le_sum (f:=fun k=>gramWeight k*Complex.normSq (basis.repr u k))
      (fun k _=>mul_nonneg (weight_pos k).le (Complex.normSq_nonneg _)) ht)

theorem positive_iff(u:Fock):0<(gram u u).re↔u≠0:=by
 constructor
 · intro h z;subst u;simp [gram] at h
 · exact gram_positive u

theorem gram_basis(t s:Occupation):
 gram (basis t) (basis s)=if t=s then (gramWeight t:ℂ) else 0:=by
 unfold gram
 simp only [Module.Basis.repr_self,Finsupp.support_single t (one_ne_zero: (1:ℂ)≠0),
   sum_singleton,Finsupp.single_eq_same,star_one,mul_one,Finsupp.single_apply]
 by_cases h:t=s <;>simp [h,eq_comm]

theorem gram_add_right(u v w:Fock):
 gram u (v+w)=gram u v+gram u w:=by
 unfold gram
 simp [map_add,Finsupp.add_apply,mul_add,Finset.sum_add_distrib]

theorem gram_smul_right(z:ℂ)(u v:Fock):gram u (z • v)=z*gram u v:=by
 unfold gram
 rw [mul_sum]
 apply sum_congr rfl
 intro t _
 simp [map_smul,Finsupp.smul_apply,smul_eq_mul]
 ring

#print axioms gram_self
#print axioms positive_iff
#print axioms gram_basis
#print axioms gram_add_right
#print axioms gram_smul_right
end AdS5CFT4.SUSY.Singleton
