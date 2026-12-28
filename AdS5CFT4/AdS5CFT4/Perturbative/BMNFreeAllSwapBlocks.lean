import AdS5CFT4.Perturbative.BMNFreeAnchoredCycles

/-! Every genuine relative transposition on the physical
cyclic word admits the exact block coordinates. Take
the unique arc not containing the original X anchor 0;
it is an ordinary nonwrapping interval (possibly ending
at the cyclic boundary). Its length is initially not
assumed to equal the prescribed vacuum cycle length. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Equiv Equiv.Perm

structure ActualBlock (n:ℕ) where
  a:ℕ
  b:ℕ
  start:ℕ
  cap:start ≤ a+1
  pos:0 < start
  size:(a+1)+(b+1)=n

def ActualBlock.coords {n:ℕ}(B:ActualBlock n):DaughterSites B.a B.b≃Fin n:=
  (blockCoordinates B.cap).trans (finCongr B.size)

def ActualBlock.startSite {n:ℕ}(B:ActualBlock n):Fin n:=
  finCongr B.size (cutStart (b:=B.b) B.cap)

def ActualBlock.endSite {n:ℕ}(B:ActualBlock n):Fin n:=
  finCongr B.size (cutEnd (b:=B.b) B.cap)

theorem ActualBlock.start_val {n:ℕ}(B:ActualBlock n):B.startSite.val=B.start:=rfl
theorem ActualBlock.end_val {n:ℕ}(B:ActualBlock n):
    B.endSite.val=(if B.start=B.a+1 then 0 else B.start+(B.b+1)):=rfl

theorem ActualBlock.left_val {n:ℕ}(B:ActualBlock n)(i:Fin (B.a+1)):
    (B.coords (Sum.inl i)).val=if i.val<B.start then i.val else i.val+(B.b+1):=rfl

theorem ActualBlock.anchor_val {n:ℕ}(B:ActualBlock n):
    (B.coords (Sum.inl 0)).val=0:=by rw [B.left_val];simp [B.pos.ne']

theorem finCongr_rotate {m n:ℕ}(E:m=n):
    (finCongr E).permCongr (finRotate m)=finRotate n:=by
  subst n;ext x;rfl

theorem finCongr_exchange {m n:ℕ}(E:m=n)(u v:Fin m):
    (finCongr E).permCongr (Equiv.swap u v)=Equiv.swap (finCongr E u) (finCongr E v):=by
  subst n;ext x;rfl

theorem ActualBlock.wiring {n:ℕ}(B:ActualBlock n):
    B.coords.permCongr (daughterRotation B.a B.b)=
      Equiv.swap B.startSite B.endSite*finRotate n:=by
  have H:=actual_block_wiring (b:=B.b) B.cap B.pos
  have S:=congrArg ((finCongr B.size).permCongr) H
  rw [Equiv.permCongr_mul,finCongr_exchange,finCongr_rotate] at S
  change _=Equiv.swap B.startSite B.endSite*finRotate n at S
  rw [←S]
  ext x
  simp [ActualBlock.coords,Equiv.permCongr_def]

theorem ordered_swap_block {n:ℕ}(u v:Fin n)(W:u.val<v.val):
    ∃B:ActualBlock n,Equiv.swap u v=Equiv.swap B.startSite B.endSite:=by
  by_cases U:u.val=0
  · let B:ActualBlock n:=⟨v.val-1,n-v.val-1,v.val,by omega,by omega,by omega⟩
    refine ⟨B,?_⟩
    have E:B.startSite=v:=by apply Fin.ext;rw [B.start_val]
    have F:B.endSite=u:=by
      apply Fin.ext
      rw [B.end_val,U]
      change (if v.val=v.val-1+1 then 0 else v.val+(n-v.val-1+1))=0
      rw [if_pos (by omega)]
    rw [E,F,Equiv.swap_comm]
  · let B:ActualBlock n:=⟨n-(v.val-u.val)-1,v.val-u.val-1,u.val,by omega,by omega,by omega⟩
    refine ⟨B,?_⟩
    have E:B.startSite=u:=by apply Fin.ext;rw [B.start_val]
    have F:B.endSite=v:=by
      apply Fin.ext
      rw [B.end_val]
      change (if u.val=n-(v.val-u.val)-1+1 then 0 else u.val+(v.val-u.val-1+1))=v.val
      rw [if_neg (by omega)]
      omega
    rw [E,F]

theorem every_swap_block {n:ℕ}(q:Equiv.Perm (Fin n))(Q:q.IsSwap):
    ∃B:ActualBlock n,q=Equiv.swap B.startSite B.endSite:=by
  obtain ⟨u,v,D,rfl⟩:=Q
  have C:u.val≠v.val:=fun E=>D (Fin.ext E)
  rcases lt_or_gt_of_ne C with W|W
  · exact ordered_swap_block u v W
  · rw [Equiv.swap_comm]
    exact ordered_swap_block v u W

#print axioms ActualBlock.wiring
#print axioms every_swap_block
end AdS5CFT4.Perturbative.BMNFreeSplit
