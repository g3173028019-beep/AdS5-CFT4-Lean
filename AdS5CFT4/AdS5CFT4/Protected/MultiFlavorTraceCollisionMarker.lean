import AdS5CFT4.Protected.MultiFlavorTraceSingleCollision
/-! All-distinct flavor labels anchor each original color slot.
An actual exponent monomial with one repeated color belongs to
exactly two trace graphs and exactly one coloring in each. -/
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorTrace
open Finset MvPolynomial
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (bag actual_Weyl_orbit_iff)
open AdS5CFT4.Protected.FlavorWick (exponents exp_iff)
open scoped Classical
variable {F:Type*}[Fintype F]{n N:ℕ}

theorem anchored_marker(f:Fin n→F)(I:Function.Injective f)(s t:TraceType n)
 (u v:Coloring N n):
 exponents (edge f t v)=exponents (edge f s u)↔
 v=u∧∀i,u (t i)=u (s i):=by
 constructor
 · intro H
   obtain ⟨p,hp⟩:=(actual_Weyl_orbit_iff _ _).mp ((exp_iff _ _).mp H)
   have P:p=1:=by
     apply Equiv.ext
     intro i
     exact (I (congrArg Prod.fst (congrFun hp i))).symm
   subst p
   have K:edge f t v=edge f s u:=by simpa using hp
   have C:v=u:=by
     funext i
     exact congrArg (fun e:Label F N=>e.2.1) (congrFun K i)
   subst v
   exact ⟨rfl,fun i=>congrArg (fun e:Label F N=>e.2.2) (congrFun K i)⟩
 · rintro ⟨rfl,H⟩
   congr 1
   funext i
   exact Prod.ext rfl (Prod.ext rfl (H i))

def collisionMarker(f:Fin (N+1)→F)(a b:Fin (N+1))(H:a≠b)(s:TraceType (N+1)):
 Label F N→₀ℕ:=exponents (edge f s (singleCollision a b H))

theorem actual_collision_coeff(f:Fin (N+1)→F)(I:Function.Injective f)(a b:Fin (N+1))(H:a≠b)
 (s t:TraceType (N+1)):
 (trace (N:=N) f t).coeff (collisionMarker f a b H s)=
 if t=s∨t=Equiv.swap a b*s then 1 else 0:=by
 rw [actual_coeff]
 unfold collisionMarker
 simp_rw [anchored_marker f I s t,collision_target a b H s t]
 by_cases E:t=s∨t=Equiv.swap a b*s <;> simp [E]

lemma swap_target_ne(a b:Fin (N+1))(H:a≠b)(s:TraceType (N+1)):
 Equiv.swap a b*s≠s:=by
 intro E
 have K:Equiv.swap a b=1:=by
   simpa [mul_assoc] using congrArg (fun t:TraceType (N+1)=>t*s⁻¹) E
 exact H (by simpa using (congrArg (fun t:TraceType (N+1)=>t a) K).symm)

theorem actual_relation_pair(f:Fin (N+1)→F)(I:Function.Injective f)
 (c:TraceType (N+1)→ℂ)(Z:(∑s:TraceType (N+1),C (c s)*trace (N:=N) f s)=0)
 (a b:Fin (N+1))(H:a≠b)(s:TraceType (N+1)):
 c (Equiv.swap a b*s)= -c s:=by
 have E:=congrArg (fun p:P F N=>p.coeff (collisionMarker f a b H s)) Z
 simp only [coeff_sum,coeff_C_mul,MvPolynomial.coeff_zero,Finsupp.zero_apply,actual_collision_coeff f I] at E
 have K(t:TraceType (N+1)):
   c t*(if t=s∨t=Equiv.swap a b*s then 1 else 0)=
    if t=s∨t=Equiv.swap a b*s then c t else 0:=by split_ifs <;>ring
 simp_rw [K,←sum_filter] at E
 have W:univ.filter (fun t:TraceType (N+1)=>t=s∨t=Equiv.swap a b*s)=
    {s,Equiv.swap a b*s}:=by ext t;simp
 rw [W,sum_pair (Ne.symm (swap_target_ne a b H s))] at E
 linear_combination E

#print axioms anchored_marker
#print axioms actual_collision_coeff
#print axioms actual_relation_pair
end AdS5CFT4.Protected.MultiFlavorTrace
