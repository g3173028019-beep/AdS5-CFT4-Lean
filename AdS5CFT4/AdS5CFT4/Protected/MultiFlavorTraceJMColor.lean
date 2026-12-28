import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Fin
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Equiv
open scoped Classical
abbrev TraceType(n:ℕ):=Equiv.Perm (Fin n)
abbrev Coloring(N n:ℕ):=Fin n→Fin N
def consistent {N n:ℕ}(e:TraceType n)(u:Coloring N n):Prop:=∀i,u (e i)=u i
abbrev Good(N:ℕ){n:ℕ}(e:TraceType n):= {u:Coloring N n // consistent e u}
def dec{n:ℕ}(p:Fin (n+1))(e:TraceType n):TraceType (n+1):=Equiv.Perm.decomposeFin.symm (p,e)
lemma dzero{n:ℕ}(p:Fin (n+1))(e:TraceType n):dec p e 0=p:=Equiv.Perm.decomposeFin_symm_apply_zero p e
lemma dsucc{n:ℕ}(p:Fin (n+1))(e:TraceType n)(i:Fin n):
 dec p e i.succ=Equiv.swap 0 p (e i).succ:=Equiv.Perm.decomposeFin_symm_apply_succ e p i
def extP{n:ℕ}(e:TraceType n):TraceType (n+1):=dec 0 e
lemma actual_decompose{n:ℕ}(p:Fin (n+1))(e:TraceType n):dec p e=Equiv.swap 0 p*extP e:=by
 ext i
 refine Fin.cases ?_ ?_ i
 · simp [extP,dzero,Equiv.Perm.mul_apply]
 · intro j;simp [extP,dsucc,Equiv.Perm.mul_apply]
def count(N:ℕ){n:ℕ}(e:TraceType n):ℕ:=Fintype.card (Good N e)
def fixedEquiv(N:ℕ){n:ℕ}(e:TraceType n):Good N (dec 0 e)≃Fin N×Good N e where
 toFun u:=(u.1 0,⟨fun i=>u.1 i.succ,fun i=>by simpa [dsucc] using u.2 i.succ⟩)
 invFun v:=⟨Fin.cons v.1 v.2.1,by
   intro i
   refine Fin.cases ?_ ?_ i
   · rw [dzero]
   · intro j;simpa [dsucc] using v.2.2 j⟩
 left_inv u:=by
   apply Subtype.ext;funext i;refine Fin.cases ?_ ?_ i
   · simp
   · intro j;simp
 right_inv v:=by
   apply Prod.ext
   · simp
   · apply Subtype.ext;funext i;simp
lemma forced{N n:ℕ}(e:TraceType n)(k:Fin n)(u:Good N (dec k.succ e)):
 u.1 k.succ=u.1 0:=by simpa only [dzero] using u.2 0
def trim{N n:ℕ}(e:TraceType n)(k:Fin n)(u:Good N (dec k.succ e)):Good N e:=⟨fun i=>u.1 i.succ,by
 intro i
 have A:=u.2 i.succ
 rw [dsucc] at A
 by_cases H:e i=k
 · rw [H,Equiv.swap_apply_right] at A
   change u.1 (e i).succ=u.1 i.succ
   rw [H]
   exact (forced e k u).trans A
 · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ((Fin.succ_injective n).ne H)] at A
   exact A⟩
def insertEquiv(N:ℕ){n:ℕ}(e:TraceType n)(k:Fin n):Good N (dec k.succ e)≃Good N e where
 toFun:=trim e k
 invFun v:=⟨Fin.cons (v.1 k) v.1,by
   intro i;refine Fin.cases ?_ ?_ i
   · simp [dzero]
   · intro j;rw [dsucc]
     have A:=v.2 j
     by_cases H:e j=k
     · rw [H] at A
       rw [H,Equiv.swap_apply_right]
       simpa using A
     · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ((Fin.succ_injective n).ne H)]
       simpa using A⟩
 left_inv u:=by
   apply Subtype.ext;funext i;refine Fin.cases ?_ ?_ i
   · exact forced e k u
   · intro j;rfl
 right_inv v:=by apply Subtype.ext;funext i;rfl

theorem actual_fixed_weight(N:ℕ){n:ℕ}(e:TraceType n):count N (dec 0 e)=N*count N e:=by
 have H:=Fintype.card_congr (fixedEquiv N e)
 simpa only [count,Fintype.card_prod,Fintype.card_fin] using H
theorem actual_insert_weight(N:ℕ){n:ℕ}(e:TraceType n)(k:Fin n):count N (dec k.succ e)=count N e:=by
 have H:=Fintype.card_congr (insertEquiv N e k)
 exact H
#print axioms actual_decompose
#print axioms actual_fixed_weight
#print axioms actual_insert_weight
end AdS5CFT4.Protected.MultiFlavorJM
