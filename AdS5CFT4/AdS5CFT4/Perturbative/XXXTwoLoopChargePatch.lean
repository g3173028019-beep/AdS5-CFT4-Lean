import AdS5CFT4.Perturbative.XXXTwoLoopChargeLocal
import Mathlib.Data.ZMod.Basic

/-! Actual finite periodic spin-wave permutations. A five-site patch
is injective for L≥5 and explicit replacement transports each
local adjacent-swap operator to the global chain. This makes a
binary local identity an identity of global operators for every
such length, not a test at L=5. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.TwoLoopOdd
open scoped BigOperators

abbrev State(L:ℕ):=ZMod L→Bool
abbrev Wave(L:ℕ):=State L→ℂ
abbrev Op(L:ℕ):=Module.End ℂ (Wave L)

def globalSwap {L:ℕ}(i:ZMod L)(x:State L):State L:=x∘Equiv.swap i (i+1)
def globalP {L:ℕ}(i:ZMod L):Op L where
  toFun f:=fun x=>f (globalSwap i x)
  map_add' f g:=rfl
  map_smul' a f:=rfl

def embed {L:ℕ}(i:ZMod L)(j:Fin 5):ZMod L:=i+(j.val:ZMod L)

theorem embed_injective {L:ℕ}[NeZero L](N:5≤L)(i:ZMod L):
    Function.Injective (embed i):=by
  intro a b E
  have F:((a.val:ℕ):ZMod L)=((b.val:ℕ):ZMod L):=add_left_cancel E
  have G:=congrArg ZMod.val F
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt N),
    Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt N)] at G
  exact Fin.ext G

def pullState {L:ℕ}(i:ZMod L)(s:State L):State5:=s∘embed i
def fill {L:ℕ}(i:ZMod L)(s:State L)(t:State5):State L:=by
  classical
  exact fun z=>if H:∃j:Fin 5,embed i j=z then t (Classical.choose H) else s z

theorem fill_at {L:ℕ}[NeZero L](N:5≤L)(i:ZMod L)(s:State L)(t:State5)(j:Fin 5):
    fill i s t (embed i j)=t j:=by
  classical
  unfold fill
  have H:∃k:Fin 5,embed i k=embed i j:=⟨j,rfl⟩
  rw [dif_pos H]
  congr 1
  exact embed_injective N i (Classical.choose_spec H)

theorem fill_out {L:ℕ}(i:ZMod L)(s:State L)(t:State5)(z:ZMod L)
    (H:¬∃j:Fin 5,embed i j=z):fill i s t z=s z:=by
  unfold fill
  rw [dif_neg H]

theorem actual_fill_original {L:ℕ}[NeZero L](N:5≤L)(i:ZMod L)(s:State L):
    fill i s (pullState i s)=s:=by
  funext z
  by_cases H:∃j:Fin 5,embed i j=z
  · obtain ⟨j,rfl⟩:=H
    rw [fill_at N]
    rfl
  · exact fill_out i s _ z H

theorem swap_injective_lift {A B:Type*}[DecidableEq A][DecidableEq B]
    {f:A→B}(F:Function.Injective f)(a b x:A):
    Equiv.swap (f a) (f b) (f x)=f (Equiv.swap a b x):=by
  by_cases X:x=a
  · subst x;simp
  by_cases Y:x=b
  · subst x;simp
  rw [Equiv.swap_apply_of_ne_of_ne (fun E=>X (F E)) (fun E=>Y (F E)),Equiv.swap_apply_of_ne_of_ne X Y]

theorem embed_succ {L:ℕ}(i:ZMod L)(k:Fin 4):
    embed i k.succ=i+(k.val:ZMod L)+1:=by
  unfold embed
  simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem actual_fill_swap {L:ℕ}[NeZero L](N:5≤L)(i:ZMod L)(k:Fin 4)
    (s:State L)(t:State5):
    globalSwap (i+(k.val:ZMod L)) (fill i s t)=fill i s (swap5 k t):=by
  have A:embed i k.castSucc=i+(k.val:ZMod L):=rfl
  have B:=embed_succ i k
  funext z
  unfold globalSwap swap5
  simp only [Function.comp_apply]
  rw [←A,show embed i k.castSucc+1=embed i k.succ by rw [A,B]]
  by_cases H:∃j:Fin 5,embed i j=z
  · obtain ⟨j,rfl⟩:=H
    rw [swap_injective_lift (embed_injective N i),fill_at N,fill_at N]
    rfl
  · have C:z≠embed i k.castSucc:=fun E=>H ⟨k.castSucc,E.symm⟩
    have D:z≠embed i k.succ:=fun E=>H ⟨k.succ,E.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne C D,fill_out i s t z H,fill_out i s _ z H]

def restrictWave {L:ℕ}(i:ZMod L)(s:State L):Wave L→ₗ[ℂ] Wave5 where
  toFun f:=fun t=>f (fill i s t)
  map_add' f g:=rfl
  map_smul' a f:=rfl

def Intertwines {L:ℕ}(R:Wave L→ₗ[ℂ] Wave5)(A:Op L)(B:Op5):Prop:=
    ∀f,R (A f)=B (R f)

theorem actual_intertwine_bond {L:ℕ}[NeZero L](N:5≤L)(i:ZMod L)(s:State L)(k:Fin 4):
    Intertwines (restrictWave i s) (globalP (i+(k.val:ZMod L))) (localP k.val):=by
  intro f;funext t
  change f (globalSwap (i+(k.val:ZMod L)) (fill i s t))=
    f (fill i s (swap5 ⟨k.val%4,Nat.mod_lt _ (by decide)⟩ t))
  have K:(⟨k.val%4,Nat.mod_lt _ (by decide)⟩:Fin 4)=k:=Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [K,actual_fill_swap N]

#print axioms actual_fill_swap
#print axioms actual_intertwine_bond
end AdS5CFT4.Perturbative.XXX.TwoLoopOdd
