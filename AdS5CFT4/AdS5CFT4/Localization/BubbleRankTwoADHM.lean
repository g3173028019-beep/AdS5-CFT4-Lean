import AdS5CFT4.Localization.BubbleRankTwoCharacter
/-! # Actual arbitrary-rank invariant ADHM data at the screened stratum
Here K=1 by the Laurent character equation, so the two adjoint ADHM
variables vanish and the original I,J satisfy (1-v_k)I_k=0,
(v_k-1)J_k=0. The following equivalence is of the stable level-zero
complex quotient data, including its original gauge scale action.
It is not a separate ad hoc rank-two determinant assumption. -/
noncomputable section
open Finset Complex
namespace AdS5CFT4.Localization.BubbleRankTwo
open BubbleResolution

structure ADHM{N:ℕ}(a b:Fin N) where
  B1:ℂ
  B2:ℂ
  I:Fin N→ℂ
  J:Fin N→ℂ
  b1_invariance:B1+1*B1-B1*1=0
  b2_invariance: -B2+1*B2-B2*1=0
  i_invariance:∀k,(1-(charge a b k:ℂ))*I k=0
  j_invariance:∀k,((charge a b k:ℂ)-1)*J k=0
  level:B1*B2-B2*B1+∑k:Fin N,I k*J k=0
  stable:∃k,I k≠0

theorem adjoint_zero{N:ℕ}{a b:Fin N}(X:ADHM a b):X.B1=0 ∧ X.B2=0:=by
  constructor
  · simpa using X.b1_invariance
  · have H:=X.b2_invariance
    simp at H
    exact H

theorem spectator_zero{N:ℕ}{a b:Fin N}(X:ADHM a b)(k:Fin N)(A:k≠a)(B:k≠b):
    X.I k=0 ∧ X.J k=0:=by
  have E:charge a b k=0:=by simp [charge,A,B]
  constructor
  · simpa [E] using X.i_invariance k
  · simpa [E] using X.j_invariance k

theorem level_pair{N:ℕ}{a b:Fin N}(D:a≠b)(X:ADHM a b):
    X.I a*X.J a+X.I b*X.J b=0:=by
  have H:=X.level
  have E(k:Fin N):X.I k*X.J k=
      (if k=a then X.I a*X.J a else 0)+(if k=b then X.I b*X.J b else 0):=by
    by_cases A:k=a
    · subst k;simp [D]
    · by_cases B:k=b
      · subst k;simp [D.symm,A]
      · simp [A,B,(spectator_zero X k A B).1]
  have S:(∑k:Fin N,X.I k*X.J k)=∑k:Fin N,((if k=a then X.I a*X.J a else 0)+(if k=b then X.I b*X.J b else 0)):=
    sum_congr rfl (fun k _↦E k)
  rw [S,sum_add_distrib,(adjoint_zero X).1,(adjoint_zero X).2] at H
  simpa using H

def activeData{N:ℕ}{a b:Fin N}(D:a≠b)(X:ADHM a b):BubbleResolution.Data where
  i0:=X.I a
  i1:=X.I b
  j0:=X.J a
  j1:=X.J b
  level:=level_pair D X
  stable:=by
    obtain ⟨k,K⟩:=X.stable
    by_cases A:k=a
    · exact Or.inl (A ▸ K)
    · by_cases B:k=b
      · exact Or.inr (B ▸ K)
      · exact (K (spectator_zero X k A B).1).elim

def embedded{N:ℕ}{a b:Fin N}(D:a≠b)(X:BubbleResolution.Data):ADHM a b where
  B1:=0
  B2:=0
  I:=fun k↦if k=a then X.i0 else if k=b then X.i1 else 0
  J:=fun k↦if k=a then X.j0 else if k=b then X.j1 else 0
  b1_invariance:=by ring
  b2_invariance:=by ring
  i_invariance:=by intro k;by_cases A:k=a <;>by_cases B:k=b <;>simp_all [charge]
  j_invariance:=by intro k;by_cases A:k=a <;>by_cases B:k=b <;>simp_all [charge]
  level:=by
    have E(k:Fin N):((if k=a then X.i0 else if k=b then X.i1 else 0)*
      (if k=a then X.j0 else if k=b then X.j1 else 0))=
      (if k=a then X.i0*X.j0 else 0)+(if k=b then X.i1*X.j1 else 0):=by
      by_cases A:k=a <;>by_cases B:k=b <;>simp_all
    simp_rw [E,sum_add_distrib]
    simpa using X.level
  stable:=by
    rcases X.stable with H|H
    · exact ⟨a,by simp [H]⟩
    · exact ⟨b,by simp [D.symm,H]⟩

theorem retraction{N:ℕ}{a b:Fin N}(D:a≠b)(X:BubbleResolution.Data):
    activeData D (embedded D X)=X:=by
  cases X
  simp [activeData,embedded,D.symm]

theorem restoration{N:ℕ}{a b:Fin N}(D:a≠b)(X:ADHM a b):
    embedded D (activeData D X)=X:=by
  cases X with
  | mk B1 B2 I J H1 H2 A B L S=>
    have E:=adjoint_zero (⟨B1,B2,I,J,H1,H2,A,B,L,S⟩:ADHM a b)
    dsimp at E
    rcases E with ⟨rfl,rfl⟩
    have HI:(fun k:Fin N↦if k=a then I a else if k=b then I b else 0)=I:=by
      funext k
      by_cases K:k=a
      · simp [K]
      · by_cases J':k=b
        · simp [K,J',D.symm]
        · simp [K,J']
          have H:=A k
          simp [charge,K,J'] at H
          exact H.symm
    have HJ:(fun k:Fin N↦if k=a then J a else if k=b then J b else 0)=J:=by
      funext k
      by_cases K:k=a
      · simp [K]
      · by_cases J':k=b
        · simp [K,J',D.symm]
        · simp [K,J']
          have H:=B k
          simp [charge,K,J'] at H
          exact H.symm
    simp [embedded,activeData,HI,HJ]

def equiv{N:ℕ}{a b:Fin N}(D:a≠b):ADHM a b≃BubbleResolution.Data where
  toFun:=activeData D
  invFun:=embedded D
  left_inv:=restoration D
  right_inv:=retraction D

def same{N:ℕ}{a b:Fin N}(X Y:ADHM a b):Prop:=
    ∃h:ℂ,h≠0 ∧ (∀k,Y.I k=h*X.I k) ∧ (∀k,h*Y.J k=X.J k)

theorem scale_equiv{N:ℕ}{a b:Fin N}(D:a≠b)(X Y:ADHM a b):
    same X Y ↔ BubbleResolution.same (activeData D X) (activeData D Y):=by
  constructor
  · rintro ⟨h,H,I,J⟩
    exact ⟨h,H,I a,I b,J a,J b⟩
  · rintro ⟨h,H,Ia,Ib,Ja,Jb⟩
    refine ⟨h,H,?_,?_⟩
    · intro k
      by_cases A:k=a
      · subst k;exact Ia
      · by_cases B:k=b
        · subst k;exact Ib
        · rw [(spectator_zero X k A B).1,(spectator_zero Y k A B).1,mul_zero]
    · intro k
      by_cases A:k=a
      · subst k;exact Ja
      · by_cases B:k=b
        · subst k;exact Jb
        · rw [(spectator_zero X k A B).2,(spectator_zero Y k A B).2,mul_zero]

/-- Act on the genuine rank-N invariant data; the embedding proves
that this contains both actual active tangent charts and no spectators. -/
def act{N:ℕ}{a b:Fin N}(D:a≠b)(d t:ℂ)(h:d≠0)(X:ADHM a b):ADHM a b:=
    embedded D (BubbleResolution.act d t h (activeData D X))

theorem fixed_pair{N:ℕ}{a b:Fin N}(D:a≠b)(d t:ℂ)(h:d≠0)(dn:d≠1)(td:t≠d)(tp:t*d≠1)(X:ADHM a b):
    same X (act D d t h X) ↔
      (X.I a≠0 ∧ X.I b=0 ∧ X.J a=0 ∧ X.J b=0) ∨
      (X.I b≠0 ∧ X.I a=0 ∧ X.J a=0 ∧ X.J b=0):=by
  rw [scale_equiv D,act,retraction,BubbleResolution.fixed d t h dn td tp]
  rfl

theorem arbitrary_rank_massless_index{N:ℕ}(x:Fin N→ℝ)(a b:Fin N)(D:a≠b)
    (R:Function.Injective x):BubbleResolution.index (Real.exp (x a-x b):ℂ) 1 1=2:=by
  have H:0<Real.exp (x a-x b):=Real.exp_pos _
  have E:Real.exp (x a-x b)≠1:=by
    intro E
    have J: x a-x b=0:=Real.exp_injective (E.trans Real.exp_zero.symm)
    exact D (R (sub_eq_zero.mp J))
  apply BubbleResolution.massless _ 1 (by exact_mod_cast H.ne') (by exact_mod_cast E)
  · exact Ne.symm (by exact_mod_cast E)
  · simpa using (show (Real.exp (x a-x b):ℂ)≠1 by exact_mod_cast E)

#print axioms equiv
#print axioms scale_equiv
#print axioms fixed_pair
#print axioms arbitrary_rank_massless_index
end AdS5CFT4.Localization.BubbleRankTwo
