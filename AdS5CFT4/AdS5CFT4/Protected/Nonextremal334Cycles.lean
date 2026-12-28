import AdS5CFT4.Protected.Nonextremal334Network

/-! All eight actual ribbon sewings. The listed finite maps are
not a guessed genus count: their constancy, exact representative
reachability under the original permutation and bijection with
the genuine orbit quotient are kernel propositions. Only the
adjacent word with the two reversed flavor pairings is planar. -/
noncomputable section
namespace AdS5CFT4.Protected.Nonextremal334
open Finset
open AdS5CFT4.Protected.ColorLoops (Orbits cycles)
open scoped Classical

abbrev faceCount:Bool→Bool→Bool→ℕ
 | false,false,false => 2
 | false,false,true => 2
 | false,true,false => 2
 | false,true,true => 4
 | true,false,false => 2
 | true,false,true => 2
 | true,true,false => 2
 | true,true,true => 2

def code:(a b c:Bool)→Fin 10→Fin (faceCount a b c)
 | false,false,false => ![0,0,1,0,0,1,1,0,1,0]
 | false,false,true => ![0,0,0,0,0,1,0,0,0,1]
 | false,true,false => ![0,0,1,0,0,0,0,1,0,0]
 | false,true,true => ![0,1,2,1,0,3,0,2,1,3]
 | true,false,false => ![0,1,1,1,0,1,1,1,0,1]
 | true,false,true => ![0,1,0,1,0,0,0,1,0,0]
 | true,true,false => ![0,1,0,1,0,0,0,0,0,1]
 | true,true,true => ![0,1,1,1,0,1,0,1,1,1]

def representative:(a b c:Bool)→Fin (faceCount a b c)→Fin 10
 | false,false,false => ![0,2]
 | false,false,true => ![0,5]
 | false,true,false => ![0,2]
 | false,true,true => ![0,1,2,5]
 | true,false,false => ![0,1]
 | true,false,true => ![0,1]
 | true,true,false => ![0,1]
 | true,true,true => ![0,1]

def steps:Bool→Bool→Bool→Fin 10→ℕ
 | false,false,false => ![0,2,0,3,5,2,1,1,3,4]
 | false,false,true => ![0,2,5,3,7,0,6,1,4,1]
 | false,true,false => ![0,4,0,5,7,2,1,1,3,6]
 | false,true,true => ![0,0,0,1,2,0,1,1,2,1]
 | true,false,false => ![0,0,3,1,2,5,4,6,1,2]
 | true,false,true => ![0,0,4,1,6,2,5,2,1,3]
 | true,true,false => ![0,0,4,1,6,2,1,3,5,2]
 | true,true,true => ![0,0,3,1,2,5,1,2,4,6]

lemma code_invariant(a b c:Bool)(i:Fin 10):
 code a b c (loop a (pairPerm b c) i)=code a b c i:=by
 cases a <;>cases b <;>cases c <;>fin_cases i <;>decide +kernel

lemma representative_code(a b c:Bool)(i:Fin (faceCount a b c)):
 code a b c (representative a b c i)=i:=by
 cases a <;>cases b <;>cases c <;>fin_cases i <;>decide +kernel

lemma power_to_rep(a b c:Bool)(i:Fin 10):
 ((loop a (pairPerm b c))^(steps a b c i)) i=representative a b c (code a b c i):=by
 cases a <;>cases b <;>cases c <;>fin_cases i <;>decide +kernel

lemma code_const(a b c:Bool){i j:Fin 10}(h:(loop a (pairPerm b c)).SameCycle i j):
 code a b c i=code a b c j:=by
 obtain ⟨m,rfl⟩:=h.exists_nat_pow_eq
 clear h
 induction m with
 | zero=>rfl
 | succ m IH=>rw [pow_succ',Equiv.Perm.mul_apply,code_invariant,←IH]

def actualFaceEquiv(a b c:Bool):Orbits (loop a (pairPerm b c))≃Fin (faceCount a b c) where
 toFun:=Quotient.lift (code a b c) (fun i j h=>code_const a b c h)
 invFun k:=Quotient.mk _ (representative a b c k)
 left_inv o:=Quotient.inductionOn o (fun i=>by
  change Quotient.mk _ (representative a b c (code a b c i))=Quotient.mk _ i
  apply Quotient.sound
  have H:(loop a (pairPerm b c)).SameCycle i (representative a b c (code a b c i)):=by
   exact ⟨(steps a b c i:ℤ),by rw [zpow_natCast,power_to_rep]⟩
  exact H.symm)
 right_inv k:=representative_code a b c k

theorem actual_cycles(a b c:Bool):cycles (loop a (pairPerm b c))=faceCount a b c:=by
 unfold cycles
 rw [Fintype.card_congr (actualFaceEquiv a b c),Fintype.card_fin]

#print axioms power_to_rep
#print axioms actual_cycles
end AdS5CFT4.Protected.Nonextremal334
