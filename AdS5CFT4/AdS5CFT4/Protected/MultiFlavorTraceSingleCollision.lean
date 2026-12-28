import AdS5CFT4.Protected.MultiFlavorTraceAntisym
/-! Exactly one color collision at the first unstable rank n=N+1.
The map is built from an actual finite equivalence on the complement
of one slot; all equality fibers and preserving permutations are
derived explicitly. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring)
open scoped Classical
variable {N:ℕ}

def collapseEquiv(b:Fin (N+1)):{i:Fin (N+1)//i≠b}≃Fin N:=
 Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun i:Fin (N+1)=>i=b),Fintype.card_subtype_eq,Fintype.card_fin,Fintype.card_fin]
    omega)

def singleCollision(a b:Fin (N+1))(h:a≠b):Coloring N (N+1):=
 fun i=>if hu:i=b then collapseEquiv b ⟨a,h⟩ else collapseEquiv b ⟨i,hu⟩

theorem collision_fiber(a b:Fin (N+1))(h:a≠b)(i j:Fin (N+1)):
 singleCollision a b h i=singleCollision a b h j↔
 i=j∨(i=a∧j=b)∨(i=b∧j=a):=by
 unfold singleCollision
 by_cases I:i=b <;>by_cases J:j=b
 · subst i;subst j;simp
 · subst i
   simp [J,Equiv.apply_eq_iff_eq,Subtype.ext_iff,h,Ne.symm J,eq_comm]
 · subst j
   simp [I,Equiv.apply_eq_iff_eq,Subtype.ext_iff,h,Ne.symm I,eq_comm]
 · simp [I,J,Equiv.apply_eq_iff_eq,Subtype.ext_iff]

theorem collision_perm(a b:Fin (N+1))(h:a≠b)(s:TraceType (N+1))
 (H:∀i,singleCollision a b h (s i)=singleCollision a b h i):
 s=1∨s=Equiv.swap a b:=by
 have O(i:Fin (N+1))(A:i≠a)(B:i≠b):s i=i:=by
   simpa [collision_fiber,A,B] using H i
 have Ha:s a=a∨s a=b:=by simpa [collision_fiber,h] using H a
 have Hb:s b=b∨s b=a:=by simpa [collision_fiber,Ne.symm h] using H b
 rcases Ha with A|A
 · left
   have B:s b=b:=Hb.resolve_right (fun Q=>h (s.injective (A.trans Q.symm)))
   apply Equiv.ext
   intro i
   by_cases I:i=a
   · subst i;exact A
   · by_cases J:i=b
     · subst i;exact B
     · exact O i I J
 · right
   have B:s b=a:=Hb.resolve_left (fun Q=>h (s.injective (A.trans Q.symm)))
   apply Equiv.ext
   intro i
   by_cases I:i=a
   · subst i;simpa using A
   · by_cases J:i=b
     · subst i;simpa using B
     · rw [Equiv.swap_apply_of_ne_of_ne I J];exact O i I J

theorem collision_target(a b:Fin (N+1))(h:a≠b)(s t:TraceType (N+1)):
 (∀i,singleCollision a b h (t i)=singleCollision a b h (s i))↔
 t=s∨t=Equiv.swap a b*s:=by
 constructor
 · intro H
   let R:=t*s⁻¹
   have K:∀i,singleCollision a b h (R i)=singleCollision a b h i:=by
     intro i
     have E:=H (s⁻¹ i)
     simpa [R,Equiv.Perm.mul_apply] using E
   rcases collision_perm a b h R K with A|A
   · left
     have E:=congrArg (fun r:TraceType (N+1)=>r*s) A
     simpa [R,mul_assoc] using E
   · right
     have E:=congrArg (fun r:TraceType (N+1)=>r*s) A
     simpa [R,mul_assoc] using E
 · rintro (rfl|rfl)
   · simp
   · intro i
     exact same_color_swap (singleCollision a b h) a b (by simp [collision_fiber,h]) (s i)

#print axioms collision_fiber
#print axioms collision_target
end AdS5CFT4.Protected.MultiFlavorTrace
