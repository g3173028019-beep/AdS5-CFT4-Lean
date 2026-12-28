import AdS5CFT4.SUSY.AnalyticOddGeneric
import AdS5CFT4.SUSY.AnalyticWardLeading

/-! Actual analytic N=4 odd-coordinate leading Ward dictionary at
generic bosonic configurations. The odd index set has 8n entries:
two 2×2 odd blocks at each point. A change of enumeration does
not alter the result. The full interacting Ward differential
operator (including derivatives of bosonic coefficient functions)
is an additive physical input. Its leading-degree part is the
actual constant odd tangent action checked independently.
Forbidden here: contact distributions, nonanalytic nilpotents and
any unproved insertion/reduction prescription. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard
variable {n:ℕ}(h:n≤4){I:Type*}[Fintype I][DecidableEq I][LinearOrder I]
def actualOrbit (e:I≃Bool×Prefix n)(U:Params K×Params K):OddVec K I:=
 fun i=>if (e i).1 then restrict h (orbitLin yGeneric xGeneric U.2) (e i).2
 else restrict h (orbitLin xGeneric yGeneric U.1) (e i).2

theorem actual_rank (e:I≃Bool×Prefix n):Function.Surjective (actualOrbit h e):=by
 intro T
 let L:Prefix n→K:=fun i=>T (e.symm (false,i))
 let P:Prefix n→K:=fun i=>T (e.symm (true,i))
 obtain ⟨U,E⟩:=all_odd_generic h (L,P)
 have el:restrict h (orbitLin xGeneric yGeneric U.1)=L:=congrArg Prod.fst E
 have ep:restrict h (orbitLin yGeneric xGeneric U.2)=P:=congrArg Prod.snd E
 refine ⟨U,?_⟩
 funext i
 unfold actualOrbit
 rw [el,ep]
 have H:=e.symm_apply_apply i
 rcases E':e i with ⟨b,j⟩
 cases b <;>simp [E',L,P] at H ⊢ <;>rw [H]

/-- A Ward operator's leading degree-(d-1) term must be the true
constant contraction when all coefficients below degree d vanish.
Since the body bosonic derivatives preserve degree and the odd
vector field off the body has degree two, this is the precise
filtration condition expected of the supplied physical operator. -/
def LeadingLaw(e:I≃Bool×Prefix n)
 (W:Params K×Params K→Grass K I→+Grass K I):Prop:=
 ∀(u:Params K×Params K)(d:ℕ)(f:Grass K I),
  0<d→(∀s:Finset I,s.card<d→coeff f s=0)→
  part (d-1) (W u f)=directionalContract (actualOrbit h e u) (part d f)

theorem actual_nilpotent_absence(e:I≃Bool×Prefix n)
 (W:Params K×Params K→Grass K I→+Grass K I)
 (law:LeadingLaw h e W)(f:Grass K I)
 (bottom:coeff f ∅=0)(Ward:∀u,W u f=0):f=0:=by
 apply nilpotent_absence (actualOrbit h e) (actual_rank h e) f bottom
 intro d hd lower u
 rw [←law u d f hd lower,Ward u]
 simp [part,coeff]

theorem actual_same_body(e:I≃Bool×Prefix n)
 (W:Params K×Params K→Grass K I→+Grass K I)
 (law:LeadingLaw h e W)(f g:Grass K I)
 (body:coeff f ∅=coeff g ∅)(hf:∀u,W u f=0)(hg:∀u,W u g=0):f=g:=by
 apply sub_eq_zero.mp
 apply actual_nilpotent_absence h e W law (f-g)
 · simpa [coeff] using sub_eq_zero.mpr body
 · intro u
   simp [map_sub,hf,hg]
#print axioms actual_rank
#print axioms actual_nilpotent_absence
#print axioms actual_same_body
end AdS5CFT4.SUSY.AnalyticWard
