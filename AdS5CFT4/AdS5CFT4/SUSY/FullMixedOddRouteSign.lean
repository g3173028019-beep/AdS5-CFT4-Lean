import AdS5CFT4.SUSY.FullMixedWickRouting
/-! The actual recursively measured Wick route weight for one
odd species is precisely its permutation sign at arbitrary length.
No assignment of a bosonic or unsigned color weight. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FullMixed
set_option backward.isDefEq.respectTransparency false

def singleOddLabel:Label 0 1:=Sum.inr 0
lemma single_odd_prefix(n:ℕ)(i:Fin n):
    prefixWeight singleOddLabel (fun _:Fin n=>singleOddLabel) i=(-1:ℂ)^i.val:=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    induction i using Fin.cases with
    | zero=>rw [prefix_zero];rfl
    | succ i=>
      rw [prefix_succ]
      change (-1:ℂ)*prefixWeight singleOddLabel (fun _:Fin n=>singleOddLabel) i=(-1:ℂ)^i.succ.val
      rw [ih,Fin.val_succ,pow_succ']

lemma firstRoute_actual_sign{n:ℕ}(i:Fin (n+1))(p:Equiv.Perm (Fin n)):
    (firstRoute i p).sign=(-1:ℤˣ)^i.val*p.sign:=by
  cases n with
  | zero=>
    have E:p=1:=Subsingleton.elim _ _
    have F:firstRoute i p=1:=by
      apply Equiv.ext;intro j;apply Fin.ext
      have A:((firstRoute i p) j).val<1:=by exact ((firstRoute i p) j).isLt
      have B:((1:Equiv.Perm (Fin (0+1))) j).val<1:=by exact ((1:Equiv.Perm (Fin (0+1))) j).isLt
      omega
    rw [F,E,show i=0 from Fin.ext (by have A:=i.isLt; omega)]
    simp
  | succ n=>
    have E:firstRoute i p=Equiv.Perm.decomposeFin'Symm i p:=by
      apply Equiv.ext
      intro j
      induction j using Fin.cases <;>simp
    rw [E,Equiv.Perm.sign_decomposeFin'Symm]

theorem actual_single_odd_route_sign(n:ℕ)(p:Equiv.Perm (Fin n)):
    routeWeight n (fun _=>singleOddLabel) (fun _=>singleOddLabel) p=(p.sign:ℤ):=by
  induction n with
  | zero=>
    have E:p=1:=Subsingleton.elim _ _
    rw [E]
    norm_num [routeWeight]
  | succ n ih=>
    obtain ⟨⟨i,q⟩,rfl⟩:=(routeEquiv n).surjective p
    change routeWeight (n+1) (fun _=>singleOddLabel) (fun _=>singleOddLabel) (firstRoute i q)=_
    rw [routeWeight_step,single_odd_prefix]
    change (-1:ℂ)^i.val*routeWeight n (fun _=>singleOddLabel) (fun _=>singleOddLabel) q=
      (((firstRoute i q).sign:ℤ):ℂ)
    rw [ih,firstRoute_actual_sign]
    simp

#print axioms firstRoute_actual_sign
#print axioms actual_single_odd_route_sign
end AdS5CFT4.SUSY.FullMixed
