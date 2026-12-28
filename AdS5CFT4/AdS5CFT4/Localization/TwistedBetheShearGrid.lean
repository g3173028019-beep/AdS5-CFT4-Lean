import AdS5CFT4.Localization.TwistedBetheGridReadout
/-! Genuine finite translations of the general standard (m,n,r)
elliptic grid. A vertical wrap carries r horizontal sites, rather
than incorrectly treating the rectangular labels as a direct product
of cyclic translations. No nonstandard root classification. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
variable {m n:ℕ}[NeZero m][NeZero n]
abbrev GGShear:=GridGroup m n

def shearCarry (p g:ZMod n):ℕ:=(p.val+g.val)/n
def shearedShift (r:ℕ)(p g:GGShear (m:=m) (n:=n)):GGShear (m:=m) (n:=n):=
  (p.1+g.1+(r*shearCarry p.2 g.2:ℕ),p.2+g.2)
def shearedUnshift (r:ℕ)(p q:GGShear (m:=m) (n:=n)):GGShear (m:=m) (n:=n):=
  (q.1-p.1-(r*shearCarry p.2 (q.2-p.2):ℕ),q.2-p.2)

def shearEquiv (r:ℕ)(p:GGShear (m:=m) (n:=n)):GGShear (m:=m) (n:=n)≃GGShear (m:=m) (n:=n) where
  toFun:=shearedShift r p
  invFun:=shearedUnshift r p
  left_inv q:=by
    have E:p.2+q.2-p.2=q.2:=by abel
    apply Prod.ext
    · unfold shearedUnshift shearedShift
      simp only [E]
      abel
    · exact E
  right_inv q:=by
    have E:p.2+(q.2-p.2)=q.2:=by abel
    apply Prod.ext
    · unfold shearedUnshift shearedShift
      simp only [Prod.fst,Prod.snd]
      abel
    · exact E

def shearedPoint (τ:ℂ)(r:ℕ)(p:GGShear (m:=m) (n:=n)):ℂ:=
  (p.1.val:ℂ)/(m:ℂ)+(p.2.val:ℂ)*((τ+(r:ℂ)/(m:ℂ))/(n:ℂ))
def shearedGrid (τ:ℂ)(r:ℕ)(p:GGShear (m:=m) (n:=n)):ℂ:=
  centered τ m n r ((labelEquiv m n).symm p)

theorem sheared_mapped_point (τ:ℂ)(r:ℕ)(p:Label m n):
    shearedPoint τ r (labelEquiv m n p)=rawPoint τ m n r p:=by
  unfold shearedPoint labelEquiv rawPoint point stepY
  change ((ZMod.finEquiv m p.1).val:ℂ)/(m:ℂ)+((ZMod.finEquiv n p.2).val:ℂ)*((τ+(r:ℂ)/(m:ℂ))/(n:ℂ))=_
  rw [equiv_val,equiv_val]
  ring

theorem sheared_diff (τ:ℂ)(r:ℕ)(p q:GGShear (m:=m) (n:=n)):
    shearedGrid τ r q-shearedGrid τ r p=shearedPoint τ r q-shearedPoint τ r p:=by
  unfold shearedGrid
  rw [centered_diff,←sheared_mapped_point,←sheared_mapped_point]
  simp only [Equiv.apply_symm_apply]

def horizontalCarry (r:ℕ)(p g:GGShear (m:=m) (n:=n)):ℕ:=
  (p.1.val+g.1.val+r*shearCarry p.2 g.2)/m
theorem horizontal_identity (r:ℕ)(p g:GGShear (m:=m) (n:=n)):
    ((shearedShift r p g).1.val:ℂ)/(m:ℂ)+(horizontalCarry r p g:ℂ)=
      (p.1.val:ℂ)/(m:ℂ)+(g.1.val:ℂ)/(m:ℂ)+(r:ℂ)*(shearCarry p.2 g.2:ℂ)/(m:ℂ):=by
  have E: (shearedShift r p g).1=((p.1.val+g.1.val+r*shearCarry p.2 g.2:ℕ):ZMod m):=by
    unfold shearedShift
    simp [Nat.cast_add,ZMod.natCast_zmod_val]
  rw [E,ZMod.val_natCast]
  unfold horizontalCarry
  have H:=congrArg (fun k:ℕ↦(k:ℂ)) (Nat.mod_add_div (p.1.val+g.1.val+r*shearCarry p.2 g.2) m)
  push_cast at H
  field_simp [show (m:ℂ)≠0 by exact_mod_cast NeZero.ne m] <;>linear_combination H

theorem vertical_identity (r:ℕ)(p g:GGShear (m:=m) (n:=n)):
    ((shearedShift r p g).2.val:ℂ)/(n:ℂ)+(shearCarry p.2 g.2:ℂ)=
      (p.2.val:ℂ)/(n:ℂ)+(g.2.val:ℂ)/(n:ℂ):=val_divmod p.2 g.2

theorem sheared_translation (τ:ℂ)(r:ℕ)(p g:GGShear (m:=m) (n:=n)):
    shearedPoint τ r (shearedShift r p g)-shearedPoint τ r p=shearedPoint τ r g-
      (horizontalCarry r p g:ℂ)-(shearCarry p.2 g.2:ℂ)*τ:=by
  unfold shearedPoint
  have H:=horizontal_identity r p g
  have V:=vertical_identity r p g
  linear_combination H+(τ+(r:ℂ)/(m:ℂ))*V
theorem sheared_weight {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(r:ℕ)(p g:GGShear (m:=m) (n:=n)):
    L τ δ (shearedGrid τ r (shearedShift r p g)-shearedGrid τ r p)=L τ δ (shearedPoint τ r g):=by
  rw [sheared_diff,sheared_translation]
  exact L_lattice T δ B _ _ _

theorem actual_sheared_convolution {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(r:ℕ)
    (v:GGShear (m:=m) (n:=n)→ℂ)(p:GGShear (m:=m) (n:=n)):
    lap τ δ (shearedGrid τ r) v p=∑g,L τ δ (shearedPoint τ r g)*(v p-v (shearedShift r p g)):=by
  unfold lap
  calc
    _=∑g:GGShear (m:=m) (n:=n),L τ δ (shearedGrid τ r (shearedShift r p g)-shearedGrid τ r p)*(v p-v (shearedShift r p g)):=
      (Equiv.sum_comp (shearEquiv r p) (fun q↦L τ δ (shearedGrid τ r q-shearedGrid τ r p)*(v p-v q))).symm
    _=_:=by simp_rw [sheared_weight T δ B]
#print axioms sheared_translation
#print axioms actual_sheared_convolution
end AdS5CFT4.Localization.TwistedBethe
