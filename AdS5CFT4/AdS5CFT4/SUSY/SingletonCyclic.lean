import AdS5CFT4.SUSY.SingletonRaising

/-! The true physical oscillator module is cyclically generated
by its degree-two scalar sector under P and the two types of Q.
This is an actual raising-operator induction, not an assertion
deduced from matching dimensions. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

section Generate
variable (M:Submodule ℂ Fock)
variable (seed:∀s:Finset (Fin 4),s.card=2→basis (0,s)∈M)
variable (pstable:∀i j v,v∈M→P i j v∈M)
variable (qstable:∀i a v,v∈M→Q i a v∈M)
variable (qbstable:∀i a v,v∈M→Qbar i a v∈M)
include seed pstable qstable qbstable

theorem generated_basis:
 ∀d:ℕ,∀m:BI→₀ℕ,∀s:Finset (Fin 4),
 na m+nb m=d→legal m s→basis (m,s)∈M:=by
 intro d
 induction d using Nat.strong_induction_on with
 | ind d ih=>
   intro m s hd hL
   have L:na m+s.card=nb m+2:=hL
   by_cases ha:0<na m
   · obtain ⟨i,hi⟩:=positive_a m ha
     by_cases hb:0<nb m
     · obtain ⟨j,hj⟩:=positive_b m hb
       let m':BI→₀ℕ:=(m-aStep i)-bStep j
       have A:na m'=na m-1:=by
        unfold m';rw [na_sub_b,na_sub_a m i hi]
       have J:0<(m-aStep i) (.inr j):=by simpa [aStep,Finsupp.tsub_apply,Finsupp.single_apply] using hj
       have B:nb m'=nb m-1:=by unfold m';rw [nb_sub_b _ _ J,nb_sub_a]
       have dlt:na m'+nb m'<d:=by omega
       have Leg:legal m' s:=by unfold legal;omega
       have pre:=ih (na m'+nb m') dlt m' s rfl Leg
       have H:=pstable i j _ pre
       rw [P_basis] at H
       have Rc:m'+bStep j+aStep i=m:=by
        unfold m';rw [recover_b _ _ J,recover_a m i hi]
       simpa only [Rc] using H
     · have bzero:nb m=0:=by omega
       have Hsc:s.card<4:=by omega
       obtain ⟨a,has⟩:∃a:Fin 4,a∉s:=by
        by_contra! all
        have H:s=univ:=eq_univ_of_forall all
        rw [H] at Hsc
        simp at Hsc
       let m':BI→₀ℕ:=m-aStep i
       let s':Finset (Fin 4):=Insert.insert a s
       have A:na m'=na m-1:=na_sub_a m i hi
       have B:nb m'=nb m:=nb_sub_a m i
       have Sc:s'.card=s.card+1:=card_insert_of_notMem has
       have dlt:na m'+nb m'<d:=by omega
       have Leg:legal m' s':=by unfold legal;omega
       have pre:=ih (na m'+nb m') dlt m' s' rfl Leg
       have H:=qstable i a _ pre
       change Q i a (basis (m',Insert.insert a s))∈M at H
       rw [Q_basis i a m' s has,recover_a m i hi] at H
       exact (M.smul_mem_iff (fermSign_ne a s has)).mp H
   · have azero:na m=0:=by omega
     by_cases hb:0<nb m
     · obtain ⟨i,hi⟩:=positive_b m hb
       have Sc:0<s.card:=by omega
       obtain ⟨a,has⟩:=card_pos.mp Sc
       let m':BI→₀ℕ:=m-bStep i
       let s':Finset (Fin 4):=s.erase a
       have A:na m'=na m:=na_sub_b m i
       have B:nb m'=nb m-1:=nb_sub_b m i hi
       have Sc':s'.card=s.card-1:=card_erase_of_mem has
       have dlt:na m'+nb m'<d:=by omega
       have Leg:legal m' s':=by unfold legal;omega
       have pre:=ih (na m'+nb m') dlt m' s' rfl Leg
       have H:=qbstable i a _ pre
       have abs:a∉s':=notMem_erase a s
       rw [Qbar_basis i a m' s' abs,recover_b m i hi] at H
       have Rc:Insert.insert a s'=s:=insert_erase has
       rw [Rc] at H
       exact (M.smul_mem_iff (fermSign_ne a s' abs)).mp H
     · have hz:nb m=0:=by omega
       have z:m=0:=both_zero m azero hz
       rw [z]
       apply seed
       omega

theorem every_physical(v:Fock)(hv:physical v):v∈M:=by
 have E:=basis.repr.symm_apply_apply v
 rw [Module.Basis.repr_symm_apply,Finsupp.linearCombination_apply] at E
 change (∑ t∈(basis.repr v).support,basis.repr v t • basis t)=v at E
 rw [←E]
 apply Submodule.sum_mem
 intro t ht
 apply M.smul_mem
 have L:legal t.1 t.2:=by
  by_contra h
  exact Finsupp.mem_support_iff.mp ht ((actual_legal_support v).mp hv t h)
 exact generated_basis M seed pstable qstable qbstable _ _ _ rfl L

end Generate
#print axioms generated_basis
#print axioms every_physical
end AdS5CFT4.SUSY.Singleton
