import AdS5CFT4.SUSY.HarmonicPlanarKernel

/-! Literal nearest-neighbour cyclic cut in the all-even finite
marked tensor sector. The cut at r reads the physical pair
(r,r+1 modulo length) and the other sites in cyclic order.
No hidden graded sign in this all-even specialization. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular.Planar
open FullMixed Finset
open scoped Classical BigOperators

def evenCut (K m:ℕ)(r:Fin (2+m)):Cut K 0 m where
  order:=Equiv.addRight r
  phase:=fun _=>1
  unit:=by intro w;simp

lemma first_slot {K m:ℕ}(r:Fin (2+m))(u:LPair K 0)(s:Spectator K 0 m):
    cut (evenCut K m r).order (u,s) r=u.1:=by
  change Fin.append ((finTwoArrowEquiv (Label K 0)).symm u) s
    ((Equiv.addRight r).symm r)=_
  have E:(Equiv.addRight r).symm r=0:=by
    apply (Equiv.addRight r).injective
    simp
  rw [E]
  rfl

lemma second_slot {K m:ℕ}(r:Fin (2+m))(u:LPair K 0)(s:Spectator K 0 m):
    cut (evenCut K m r).order (u,s) (r+1)=u.2:=by
  change Fin.append ((finTwoArrowEquiv (Label K 0)).symm u) s
    ((Equiv.addRight r).symm (r+1))=_
  have E:(Equiv.addRight r).symm (r+1)=1:=by
    apply (Equiv.addRight r).injective
    simp [add_comm]
  rw [E,←show Fin.castAdd m (1:Fin 2)=(1:Fin (2+m)) from by ext; simp [Nat.mod_eq_of_lt (by omega:1<2+m)],Fin.append_left]
  rfl

lemma spectator_slot {K m:ℕ}(r:Fin (2+m))(u:LPair K 0)(s:Spectator K 0 m)(j:Fin m):
    cut (evenCut K m r).order (u,s) ((Fin.natAdd 2 j)+r)=s j:=by
  change Fin.append ((finTwoArrowEquiv (Label K 0)).symm u) s
    ((Equiv.addRight r).symm ((Fin.natAdd 2 j)+r))=_
  rw [show (Equiv.addRight r).symm ((Fin.natAdd 2 j)+r)=Fin.natAdd 2 j from
    by apply (Equiv.addRight r).injective; simp]
  exact Fin.append_right _ _ _

theorem actual_even_cyclic_kernel {K m:ℕ}(M:Mark K 0)(h:orthonormal M)
    (v:Word K 0 m→ℂ):
    (∑w:Word K 0 m,star (v w)*chainH M (evenCut K m) v w).re=0 ↔
      ∀r:Fin (2+m),∀s:Spectator K 0 m,∀θ:ℝ,
        HarmonicPair.T θ (synth M (read (evenCut K m r) v s))=
          synth M (read (evenCut K m r) v s):=
  chain_zero_iff M h _ v

#print axioms first_slot
#print axioms second_slot
#print axioms spectator_slot
#print axioms actual_even_cyclic_kernel
end AdS5CFT4.SUSY.MarkedAngular.Planar
