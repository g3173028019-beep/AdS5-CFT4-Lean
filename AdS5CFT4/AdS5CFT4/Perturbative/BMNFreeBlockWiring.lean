import AdS5CFT4.Perturbative.BMNFreeBlockCoordinates

/-! The literal cyclic successor on the parent word is
cut at the start and end of the deleted vacuum block.
Both the finite coordinate map and the relative
transposition are explicit, including a block ending
at the cyclic boundary. Every actual admissible
physical start thus realizes a genuine Wick cut. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm


theorem rotate_next_val {n:ℕ}(i:Fin n):
    (finRotate n i).val=if i.val+1=n then 0 else i.val+1:=by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    rw [coe_finRotate]
    have E:i=Fin.last n↔i.val+1=n+1:=by
      rw [Fin.ext_iff,Fin.val_last];omega
    by_cases W:i=Fin.last n
    · rw [if_pos W,if_pos (E.mp W)]
    · rw [if_neg W,if_neg (fun P=>W (E.mpr P))]

theorem swap_val {n:ℕ}(u v x:Fin n):
    (Equiv.swap u v x).val=if x.val=u.val then v.val else if x.val=v.val then u.val else x.val:=by
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;>rfl

def skipBlock (K s i:ℕ):ℕ:=if i<s then i else i+K
def cyclicNext (n i:ℕ):ℕ:=if i+1=n then 0 else i+1
def swapNat (u v x:ℕ):ℕ:=if x=u then v else if x=v then u else x
def endBlock (M K s:ℕ):ℕ:=if s=M then 0 else s+K

theorem numeric_left_cut {M K s i:ℕ}(Kp:0 < K)(P:0 < s)(S:s≤M)(I:i<M):
    skipBlock K s (cyclicNext M i)=swapNat s (endBlock M K s)
      (cyclicNext (M+K) (skipBlock K s i)):=by
  unfold skipBlock cyclicNext swapNat endBlock
  by_cases A:i+1=M
  · by_cases V:s=M
    · simp [A,V,P,show i<s by omega,show i+1≠M+K by omega] <;> split_ifs <;> omega
    · simp [A,V,P,show ¬i<s by omega,show i+K+1=M+K by omega,
        show (0:ℕ)≠s by omega,show (0:ℕ)≠s+K by omega]
  · by_cases V:i<s
    · by_cases W:i+1=s
      · simp [A,V,W,show s≠M by omega,show s≠M+K by omega]
      · by_cases E:s=M
        · simp [A,V,W,E,show i+1<s by omega,show i+1≠M+K by omega,
            show i+1≠0 by omega] <;> split_ifs <;> omega
        · simp [A,V,W,E,show i+1<s by omega,show i+1≠M+K by omega,
            show i+1≠s+K by omega]
    · simp [A,V,show ¬i+1<s by omega,show s≠M by omega,
        show i+K+1≠M+K by omega,show i+K+1≠s by omega,
        show i+K+1≠s+K by omega,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> split_ifs <;> omega

theorem numeric_right_cut {M K s i:ℕ}(Kp:0 < K)(P:0 < s)(S:s≤M)(I:i<K):
    s+cyclicNext K i=swapNat s (endBlock M K s) (cyclicNext (M+K) (s+i)):=by
  unfold cyclicNext endBlock swapNat
  by_cases A:i+1=K
  · by_cases E:s=M
    · simp [A,E,show s+i+1=M+K by omega,show (0:ℕ)≠s by omega] <;> split_ifs <;> omega
    · simp [A,E,show s+i+1≠M+K by omega,show s+i+1≠s by omega,
        show s+i+1=s+K by omega]
  · by_cases E:s=M
    · simp [A,E,show s+i+1≠M+K by omega,show s+i+1≠s by omega,
        show s+i+1≠0 by omega,Nat.add_assoc]
    · simp [A,E,show s+i+1≠M+K by omega,show s+i+1≠s by omega,
        show s+i+1≠s+K by omega,Nat.add_assoc] <;> split_ifs <;> omega

set_option backward.isDefEq.respectTransparency false in
theorem actual_block_wiring {a b s:ℕ}(S:s≤a+1)(P:0 < s):
    (blockCoordinates (b:=b) S).permCongr (daughterRotation a b)=
      Equiv.swap (cutStart (b:=b) S) (cutEnd S)*finRotate ((a+1)+(b+1)):=by
  let e:=blockCoordinates (b:=b) S
  apply Equiv.ext
  intro x
  obtain ⟨i,rfl⟩:=e.surjective x
  change e (daughterRotation a b (e.symm (e i))) =
    Equiv.swap (cutStart (b:=b) S) (cutEnd S) (finRotate ((a+1)+(b+1)) (e i))
  rw [e.symm_apply_apply]
  apply Fin.ext
  rw [swap_val]
  change (e (daughterRotation a b i)).val =
    if (finRotate ((a+1)+(b+1)) (e i)).val=s then
      (if s=a+1 then 0 else s+(b+1))
    else if (finRotate ((a+1)+(b+1)) (e i)).val=(if s=a+1 then 0 else s+(b+1))
      then s else (finRotate ((a+1)+(b+1)) (e i)).val
  cases i with
  | inl i =>
    change (e (Sum.inl (finRotate (a+1) i))).val = _
    simpa only [e,block_left_val,rotate_next_val,skipBlock,cyclicNext,swapNat,endBlock] using
      (numeric_left_cut (M:=a+1) (K:=b+1) (i:=i.val) (by omega) P S i.isLt)
  | inr i =>
    change (e (Sum.inr (finRotate (b+1) i))).val = _
    simpa only [e,block_right_val,rotate_next_val,cyclicNext,swapNat,endBlock] using
      (numeric_right_cut (M:=a+1) (K:=b+1) (i:=i.val) (by omega) P S i.isLt)

theorem actual_block_compatible {a b s:ℕ}(S:s≤a+1)(P:0 < s)
    (j:Fin (a+1))(J:0 < j.val)(L:ℕ)
    (H:(if j.val<s then j.val else j.val+(b+1))=L+1)
    (eChild:DaughterSites a b≃WordSites a b):
    Nonempty (FixedCutFiber (daughterFlavor j∘eChild.symm)
      (fun i=>parentLetter L i.val) (finRotate ((a+1)+(b+1)))
      (eChild.permCongr (daughterRotation a b)) (cutStart (b:=b) S) (cutEnd S)):=by
  have C: daughterFlavor j∘(blockCoordinates (b:=b) S).symm=
      fun i:WordSites a b=>parentLetter L i.val:=by
    have F:=actual_block_flavors (b:=b) S P j J L H
    funext x
    rw [Function.comp_apply,F,Function.comp_apply,Equiv.apply_symm_apply]
  rw [←C]
  exact ⟨explicitCutRelabel j (blockCoordinates S) eChild _ _ _ (actual_block_wiring S P)⟩

#print axioms actual_block_wiring
#print axioms actual_block_compatible
end AdS5CFT4.Perturbative.BMNFreeSplit
