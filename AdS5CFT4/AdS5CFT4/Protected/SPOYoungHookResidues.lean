import AdS5CFT4.Protected.SPOYoungRootAlternant
/-! Exact support of the root probe at J colors and J boxes. The
single raised filled-sea occupation is derived by counting quotient
and residue of each actual admissible Young oscillator level. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact
open Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open scoped Classical

/-- The occupied levels are the original filled sea with a hole a
and one formerly absent level a+J. -/
def HookAt {N:ℕ}(m:GNO N)(J a:ℕ):Prop:=
 a<N ∧ N≤a+J ∧ ∀k:ℕ,k∈Set.range (fill m).val ↔ (k<N ∧ k≠a) ∨ k=a+J

def IsHook {N:ℕ}(m:GNO N)(J:ℕ):Prop:=∃a,HookAt m J a

lemma one_positive_quotient{J:ℕ}(q:Fin J→ℕ)(H:∑i,q i=1):
 ∃a,∀i,q i=if i=a then 1 else 0:=by
 have E:∃a,0<q a:=by
  by_contra! B
  have Z:∀i,q i=0:=fun i=>by have T:=B i;omega
  simp [Z] at H
 obtain ⟨a,ha⟩:=E
 have S:∑i∈(univ.erase a),q i+q a=1:=by rwa [Finset.sum_erase_add _ _ (mem_univ _)]
 have ha1:q a=1:=by omega
 have Z:∑i∈(univ.erase a),q i=0:=by omega
 refine ⟨a,fun i=>?_⟩
 by_cases hi:i=a
 · simp [hi,ha1]
 · rw [if_neg hi]
   exact (Finset.sum_eq_zero_iff_of_nonneg (fun i (_:i∈univ.erase a)=>Nat.zero_le (q i))).mp Z i
     (by simp [hi])

theorem quotient_sum{J:ℕ}(hJ:0<J)(m:GNO J)(hm:boxes m=J)
 (h:Function.Injective (residues hJ (fill m).val)):
 ∑i:Fin J,(fill m).val i/J=1:=by
 let u:Fin J→ℕ:=(fill m).val
 let p:=Equiv.ofBijective (residues hJ u) (Finite.injective_iff_bijective.mp h)
 have E:∑i:Fin J,(p i).val=staircase J:=Equiv.sum_comp p Fin.val
 have D(i:Fin J):u i=(p i).val+J*(u i/J):=(Nat.mod_add_div (u i) J).symm
 have S:momentum (fill m)=staircase J+J*(∑i:Fin J,u i/J):=by
  unfold momentum
  change (∑i,u i)=_
  calc (∑i,u i) = ∑i,((p i).val+J*(u i/J)):=Finset.sum_congr rfl (fun i _=>D i)
       _=_:=by rw [Finset.sum_add_distrib,←Finset.mul_sum,E]
 rw [sum_occupied,hm] at S
 apply Nat.mul_left_cancel hJ
 change J*(∑i:Fin J,u i/J)=J*1
 omega

theorem base_hook_of_injective{J:ℕ}(hJ:0<J)(m:GNO J)(hm:boxes m=J)
 (h:Function.Injective (residues hJ (fill m).val)):IsHook m J:=by
 let u:Fin J→ℕ:=(fill m).val
 let p:=Equiv.ofBijective (residues hJ u) (Finite.injective_iff_bijective.mp h)
 obtain ⟨q,hq⟩:=one_positive_quotient (fun i=>u i/J) (quotient_sum hJ m hm h)
 have D(i:Fin J):u i=(p i).val+J*(if i=q then 1 else 0):=by
  rw [←hq]
  exact (Nat.mod_add_div (u i) J).symm
 let a:ℕ:=(p q).val
 refine ⟨a,(p q).isLt,by omega,fun k=>?_⟩
 constructor
 · rintro ⟨i,rfl⟩
   change (u i<J ∧ u i≠a)∨u i=a+J
   by_cases I:i=q
   · right;rw [D,I];simp [a]
   · left;rw [D,if_neg I,mul_zero,add_zero]
     exact ⟨(p i).isLt,fun E=>I (p.injective (Fin.ext E))⟩
 · rintro (⟨hk,hka⟩|rfl)
   · let i:=p.symm ⟨k,hk⟩
     have E:(p i).val=k:=by simp [i]
     have I:i≠q:=by intro H;rw [H] at E;exact hka E.symm
     refine ⟨i,?_⟩
     change u i=k
     simp [D i,I,E]
   · refine ⟨q,?_⟩
     change u q=a+J
     simp [D q,a]

theorem base_injective_of_hook{J:ℕ}(hJ:0<J)(m:GNO J)(h:IsHook m J):
 Function.Injective (residues hJ (fill m).val):=by
 obtain ⟨a,ha,_,H⟩:=h
 intro i j E
 have A:= (H ((fill m).val i)).mp ⟨i,rfl⟩
 have B:= (H ((fill m).val j)).mp ⟨j,rfl⟩
 have R:=congrArg Fin.val E
 change (fill m).val i%J=(fill m).val j%J at R
 apply (fill m).property.injective
 rcases A with A|A <;> rcases B with B|B
 · simpa [Nat.mod_eq_of_lt A.1,Nat.mod_eq_of_lt B.1] using R
 · rw [Nat.mod_eq_of_lt A.1,B,Nat.add_mod_right,Nat.mod_eq_of_lt ha] at R
   exact False.elim (A.2 R)
 · rw [A,Nat.add_mod_right,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt B.1] at R
   exact False.elim (B.2 R.symm)
 · exact A.trans B.symm

theorem base_hook_iff{J:ℕ}(hJ:0<J)(m:GNO J)(hm:boxes m=J):
 Function.Injective (residues hJ (fill m).val)↔IsHook m J:=
 ⟨base_hook_of_injective hJ m hm,base_injective_of_hook hJ m⟩

#print axioms base_hook_iff
end AdS5CFT4.Protected.SPOExact
