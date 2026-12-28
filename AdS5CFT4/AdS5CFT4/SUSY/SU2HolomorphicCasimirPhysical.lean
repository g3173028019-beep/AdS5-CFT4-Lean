import AdS5CFT4.SUSY.SU2HolomorphicPauliSew

/-! Original physical SU(2) color F-term Hamiltonian in
the genuine Pauli chart, for any finite flavor set. The
unordered flavor-pair source agrees with the ordered
Casimir expression including its finite normal-order
shift. For N=4 SYM the three holomorphic scalars are the
intended f=3 sector; no generic-color statement is made. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial Finset
open scoped BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]

lemma sum_strict_pair {R:Type*}[AddCommMonoid R](g:F→F→R):
    (∑a:F,∑b:F,if a<b then g a b else 0)=
      ∑e:HolomorphicFterm.Pair F,g e.val.1 e.val.2:=by
  rw [←Fintype.sum_prod_type' (fun a b:F=>if a<b then g a b else 0),←Finset.sum_filter]
  simpa only [Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=fun e:F×F=>e.1<e.2) (fun e:F×F=>g e.1 e.2)).symm

lemma ordered_unordered_pairs(p:V F):
    orderedPairH p=2*∑e:HolomorphicFterm.Pair F,pairForm e.val.1 e.val.2 p:=by
  have Q(a b:F):pairForm a b p=
      (if a<b then pairForm a b p else 0)+(if b<a then pairForm b a p else 0):=by
    rcases lt_trichotomy a b with H|H|H
    · simp [H,not_lt_of_ge H.le]
    · subst b;simp [pairForm_self]
    · rw [pairForm_symm a b]
      simp [H,not_lt_of_ge H.le]
  unfold orderedPairH
  have R:(∑a:F,∑b:F,pairForm a b p)=
      ∑a:F,∑b:F,((if a<b then pairForm a b p else 0)+(if b<a then pairForm b a p else 0)):=by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    exact Q a b
  rw [R]
  simp_rw [Finset.sum_add_distrib]
  have E:(∑a:F,∑b:F,if b<a then pairForm b a p else 0)=
      ∑a:F,∑b:F,if a<b then pairForm a b p else 0:=by rw [Finset.sum_comm]
  rw [E,←two_mul,sum_strict_pair (fun a b=>pairForm a b p)]

theorem physical_SU2_H_casimir(p:V F):
    pauliRead (HolomorphicFterm.H (pauliEmbed p))=
      occupation (occupation p)+((Fintype.card F:V F)-1)*occupation p-flavorCasimir p:=by
  rw [actual_unordered_color_H,←ordered_unordered_pairs,actual_flavor_casimir]

/-- Explicit physically relevant f=3 specialization of
the independently proved arbitrary finite-flavor identity. -/
theorem N4_three_holomorphic_H(p:V (Fin 3)):
    pauliRead (HolomorphicFterm.H (pauliEmbed p))=
      occupation (occupation p)+2*occupation p-flavorCasimir p:=by
  rw [physical_SU2_H_casimir]
  norm_num

#print axioms ordered_unordered_pairs
#print axioms physical_SU2_H_casimir
#print axioms N4_three_holomorphic_H
end AdS5CFT4.SUSY.SU2Holomorphic
