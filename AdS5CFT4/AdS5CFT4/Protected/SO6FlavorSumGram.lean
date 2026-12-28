import AdS5CFT4.Protected.SO6TwoFlavorWick
/-! Actual SO(6) flavor sum of two-letter-pair quartic packets.
The genuine Wick sewing forces the unordered pair of flavor labels
on both sides to coincide. The six diagonal and sixty effective
distinct-flavor contributions follow from this exact support, not
from independently treating multitrace fields as Gaussian. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Finset Matrix
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma flavor_range(s t:Fin 6)(i:Fin 4):flavors s t i=s∨flavors s t i=t:=by
 fin_cases i <;>simp [flavors]

theorem matching_unordered(s t u v:Fin 6)(p:Equiv.Perm (Fin 4))
 (H:flavors u v∘p=flavors s t):
 (u=s∧v=t)∨(u=t∧v=s):=by
 have U:=congrFun H (p.symm 0)
 have V:=congrFun H (p.symm 2)
 simp only [Function.comp_apply,Equiv.apply_symm_apply,flavors,Matrix.cons_val_zero] at U V
 change u=flavors s t (p.symm 0) at U
 change v=flavors s t (p.symm 2) at V
 have U':u=s∨u=t:=by rw [U];exact flavor_range s t (p.symm 0)
 have V':v=s∨v=t:=by rw [V];exact flavor_range s t (p.symm 2)
 have S:=congrFun H 0
 have T:=congrFun H 2
 change flavors u v (p 0)=s at S
 change flavors u v (p 2)=t at T
 have S':s=u∨s=v:=by rw [←S];exact flavor_range u v (p 0)
 have T':t=u∨t=v:=by rw [←T];exact flavor_range u v (p 2)
 grind

theorem flavor_orthogonal(A B:(Fin 4→ι)→ℂ)(s t u v:Fin 6)
 (H:¬((u=s∧v=t)∨(u=t∧v=s))):
 Gaussian.inner (weightedPacket (flavors s t) A) (weightedPacket (flavors u v) B)=0:=by
 rw [actual_weighted_packet]
 apply sum_eq_zero;intro p _
 rw [if_neg (fun E=>H (matching_unordered s t u v p E))]

def totalPacket(A:(Fin 4→ι)→ℂ):R ι:=∑s:Fin 6,∑t:Fin 6,weightedPacket (flavors s t) A

theorem total_flavor_gram(A B:(Fin 4→ι)→ℂ)(g0 g1:ℂ)
 (Sym:∀s t:Fin 6,weightedPacket (flavors s t) B=weightedPacket (flavors t s) B)
 (D:∀s:Fin 6,Gaussian.inner (weightedPacket (flavors s s) A) (weightedPacket (flavors s s) B)=g0)
 (E:∀s t:Fin 6,s≠t→Gaussian.inner (weightedPacket (flavors s t) A) (weightedPacket (flavors s t) B)=g1):
 Gaussian.inner (totalPacket A) (totalPacket B)=6*g0+60*g1:=by
 unfold totalPacket
 simp only [inner_sum_left,inner_sum_right]
 have F(s t u v:Fin 6):
   Gaussian.inner (weightedPacket (flavors s t) A) (weightedPacket (flavors u v) B)=
    if (u=s∧v=t)∨(u=t∧v=s) then (if s=t then g0 else g1) else 0:=by
   by_cases J:(u=s∧v=t)∨(u=t∧v=s)
   · rw [if_pos J]
     rcases J with ⟨U,V⟩|⟨U,V⟩
     · subst u;subst v
       by_cases H:s=t
       · subst t;simpa using D s
       · simpa [H] using E s t H
     · subst u;subst v
       rw [Sym t s]
       by_cases H:s=t
       · subst t;simpa using D s
       · simpa [H] using E s t H
   · rw [if_neg J,flavor_orthogonal A B s t u v J]
 -- The exact coefficient is symmetric in the two source pairs.
 have K(u v:Fin 6):
   (∑s:Fin 6,∑t:Fin 6,Gaussian.inner (weightedPacket (flavors s t) A)
        (weightedPacket (flavors u v) B))=if u=v then g0 else 2*g1:=by
   simp_rw [F]
   by_cases H:u=v
   · subst v
     rw [if_pos rfl]
     have Q(s t:Fin 6):
        (if (u=s∧u=t)∨(u=t∧u=s) then (if s=t then g0 else g1) else 0)=
          if s=u∧t=u then g0 else 0:=by
        by_cases S:s=u <;>by_cases T:t=u <;>simp_all <;>grind
     simp_rw [Q,ite_and]
     simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
   · rw [if_neg H]
     have Q(s t:Fin 6):
      (if (u=s∧v=t)∨(u=t∧v=s) then (if s=t then g0 else g1) else 0)=
       (if s=u∧t=v then g1 else 0)+(if s=v∧t=u then g1 else 0):=by
      by_cases J:s=u∧t=v <;>by_cases K:s=v∧t=u
      · rcases J with ⟨U,V⟩;subst s;subst t;exact False.elim (H K.1)
      · rcases J with ⟨U,V⟩;subst s;subst t;simp [H,Ne.symm H]
      · rcases K with ⟨U,V⟩;subst s;subst t;simp [Ne.symm H,H]
      · have R:¬(u=s∧v=t):=fun E=>J ⟨E.1.symm,E.2.symm⟩
        have S:¬(u=t∧v=s):=fun E=>K ⟨E.2.symm,E.1.symm⟩
        simp [J,K,R,S]
     simp_rw [Q,Finset.sum_add_distrib,ite_and]
     simp [Finset.sum_ite_eq,Finset.sum_ite_eq',two_mul]

 simp_rw [K]
 have R(u:Fin 6):(∑v:Fin 6,if u=v then g0 else 2*g1)=g0+10*g1:=by
   fin_cases u <;>norm_num [Fin.sum_univ_succ] <;>ring
 simp_rw [R]
 simp [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 ring

#print axioms matching_unordered
#print axioms flavor_orthogonal
#print axioms total_flavor_gram
end AdS5CFT4.Protected.RectangularGram
