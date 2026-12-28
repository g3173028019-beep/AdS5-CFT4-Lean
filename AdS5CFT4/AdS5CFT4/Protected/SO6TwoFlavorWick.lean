import AdS5CFT4.Protected.SO6QuarticPacketFields
/-! The actual two-X two-Y Wick sewings restrict to exactly
four pair-preserving permutations. This is finite slot algebra
only, uniform in the physical color rank and including all
coincident color labels. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Finset Equiv
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def swap01:Equiv.Perm (Fin 4):=Equiv.swap 0 1
def swap23:Equiv.Perm (Fin 4):=Equiv.swap 2 3
def pairPerm(i:Fin 4):Equiv.Perm (Fin 4):=![1,swap01,swap23,swap01*swap23] i
def pairLabel:Fin 4→Bool:=![false,false,true,true]

lemma pairPerm_injective:Function.Injective pairPerm:=by decide +kernel
lemma pairPerm_read(p:Equiv.Perm (Fin 4)):
 pairLabel∘p=pairLabel↔∃i:Fin 4,pairPerm i=p:=by
  -- Finite check of the 4-letter group, not a color expansion.
  have E:∀p:Equiv.Perm (Fin 4),pairLabel∘p=pairLabel↔∃i:Fin 4,pairPerm i=p:=by decide +kernel
  exact E p
lemma pairPerm_inverse(i:Fin 4):(pairPerm i).symm=pairPerm i:=by fin_cases i <;>decide +kernel

theorem true_pair_matching{s t:Fin 6}(H:s≠t)(p:Equiv.Perm (Fin 4)):
 flavors s t∘p=flavors s t↔pairLabel∘p=pairLabel:=by
 let q:Bool→Fin 6:=fun b=>if b then t else s
 have F:flavors s t=q∘pairLabel:=by funext i;fin_cases i <;>rfl
 have Q:Function.Injective q:=by intro a b;cases a <;>cases b <;>simp [q,H,Ne.symm H]
 rw [F]
 constructor
 · intro E;funext i;exact Q (congrFun E i)
 · intro E;rw [Function.comp_assoc,E]

lemma pair_sum{R:Type*}[AddCommMonoid R](F:Equiv.Perm (Fin 4)→R):
 (∑p:Equiv.Perm (Fin 4),if pairLabel∘p=pairLabel then F p else 0)=∑i:Fin 4,F (pairPerm i):=by
 let e:Fin 4≃{p:Equiv.Perm (Fin 4)//pairLabel∘p=pairLabel}:=Equiv.ofBijective
   (fun i=>⟨pairPerm i,(pairPerm_read _).mpr ⟨i,rfl⟩⟩)
   ⟨by intro i j H;exact pairPerm_injective (congrArg Subtype.val H),
    by intro p;obtain ⟨i,H⟩:=(pairPerm_read p.val).mp p.property
       exact ⟨i,Subtype.ext H⟩⟩
 rw [←Finset.sum_filter]
 calc _=∑p:{p:Equiv.Perm (Fin 4)//pairLabel∘p=pairLabel},F p.val:=by
        exact (Finset.sum_subtype_eq_sum_filter F).symm
      _=_:=by rw [←Equiv.sum_comp e];rfl

def pairSym(A:(Fin 4→ι)→ℂ)(u:Fin 4→ι):ℂ:=
 (A u+A (u∘swap01)+A (u∘swap23)+A (u∘((swap01*swap23:Equiv.Perm (Fin 4)):Fin 4→Fin 4)))/4

theorem actual_two_flavor_packet{s t:Fin 6}(H:s≠t)(A B:(Fin 4→ι)→ℂ):
 Gaussian.inner (weightedPacket (flavors s t) A) (weightedPacket (flavors s t) B)=
  4*∑u:Fin 4→ι,conj (A u)*pairSym B u:=by
 rw [actual_weighted_packet]
 simp_rw [true_pair_matching H,pair_sum,pairPerm_inverse]
 rw [sum_comm]
 simp_rw [Fin.sum_univ_succ]
 simp only [pairPerm,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,
     Equiv.Perm.coe_one,Function.comp_id,add_zero]
 rw [Finset.mul_sum]
 apply sum_congr rfl;intro u _
 unfold pairSym
 ring

#print axioms pairPerm_read
#print axioms actual_two_flavor_packet
end AdS5CFT4.Protected.RectangularGram
