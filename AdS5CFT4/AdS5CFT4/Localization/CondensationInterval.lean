import AdS5CFT4.Localization.CondensationSlabCells
/-! # Genuine relative interval cochains with arbitrary subdivision
m interior vertices and m+1 oriented edges, both end vertices fixed
to zero. The incidence derivative is literally right vertex minus
left vertex. Its image is exactly the edge vectors of total sum zero,
over every Z_N (including composite N) and for every m≥0. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.CondensationSlab
variable {N:ℕ} [NeZero N]
abbrev Interior(N m:ℕ):=Fin m→ZMod N
abbrev Edges(N m:ℕ):=Fin (m+1)→ZMod N
def edgeDelta{m:ℕ}(v:Interior N m):Edges N m:=
    fun i↦Fin.snoc (α:=fun _ : Fin (m+1) => ZMod N) v 0 i-Fin.cons (α:=fun _ : Fin (m+1) => ZMod N) 0 v i
def edgeSum{m:ℕ}(e:Edges N m):ZMod N:=∑i,e i
theorem delta_sum_zero{m:ℕ}(v:Interior N m):edgeSum (edgeDelta v)=0:=by
  unfold edgeSum edgeDelta
  rw [sum_sub_distrib,Fin.sum_univ_castSucc (fun i:Fin (m+1)↦Fin.snoc (α:=fun _ : Fin (m+1) => ZMod N) v 0 i),
    Fin.sum_univ_succ (fun i:Fin (m+1)↦Fin.cons (α:=fun _ : Fin (m+1) => ZMod N) 0 v i)]
  simp
theorem delta_zero_implies{m:ℕ}(v:Interior N m)(H:edgeDelta v=0):v=0:=by
  have E(i:Fin (m+1)):Fin.snoc (α:=fun _ : Fin (m+1) => ZMod N) v 0 i=Fin.cons (α:=fun _ : Fin (m+1) => ZMod N) 0 v i:=by
    exact sub_eq_zero.mp (congrFun H i)
  have T:∀k:ℕ,∀hk:k < m,v ⟨k,hk⟩=0:=by
    intro k
    induction k with
    | zero=>
      intro hk
      have J:=E ((⟨0,hk⟩:Fin m).castSucc)
      rw [Fin.snoc_castSucc] at J
      have K:((⟨0,hk⟩:Fin m).castSucc)=0:=rfl
      rw [K,Fin.cons_zero] at J
      exact J
    | succ k ih=>
      intro hk
      have J:=E ((⟨k+1,hk⟩:Fin m).castSucc)
      rw [Fin.snoc_castSucc] at J
      have L:((⟨k+1,hk⟩:Fin m).castSucc)=(⟨k,by omega⟩:Fin m).succ:=rfl
      rw [L,Fin.cons_succ] at J
      exact J.trans (ih (by omega))
  funext i;exact T i.val i.isLt
theorem delta_sub{m:ℕ}(v w:Interior N m):edgeDelta (v-w)=edgeDelta v-edgeDelta w:=by
  funext i
  unfold edgeDelta
  have A:Fin.snoc (α:=fun _ : Fin (m+1) => ZMod N) (v-w) 0 i=Fin.snoc (α:=fun _ : Fin (m+1) => ZMod N) v 0 i-Fin.snoc (α:=fun _ : Fin (m+1) => ZMod N) w 0 i:=by
    refine Fin.lastCases ?_ (fun j↦?_) i <;> simp
  have B:Fin.cons (α:=fun _ : Fin (m+1) => ZMod N) 0 (v-w) i=Fin.cons (α:=fun _ : Fin (m+1) => ZMod N) 0 v i-Fin.cons (α:=fun _ : Fin (m+1) => ZMod N) 0 w i:=by
    refine Fin.cases ?_ (fun j↦?_) i <;> simp
  rw [A,B];simp [Pi.sub_apply];ring
theorem delta_injective(m:ℕ):Function.Injective (edgeDelta (N:=N) (m:=m)):=by
  intro v w H
  have J:edgeDelta (v-w)=0:=by rw [delta_sub,H,sub_self]
  exact sub_eq_zero.mp (delta_zero_implies _ J)
def edgeEquivSum(m:ℕ):Edges N m≃Interior N m×ZMod N where
  toFun e:=(Fin.init e,edgeSum e)
  invFun z:=Fin.snoc (α:=fun _ : Fin (m+1) => ZMod N) z.1 (z.2-∑i,z.1 i)
  left_inv e:=by
    funext i
    refine Fin.lastCases ?_ (fun j↦?_) i
    · dsimp only
      rw [Fin.snoc_last,edgeSum,Fin.sum_univ_castSucc]
      simp [Fin.init]
    · simp [Fin.init]
  right_inv z:=by
    apply Prod.ext
    · simp [Fin.init]
    · simp [edgeSum,Fin.sum_univ_castSucc]
def zeroSumEquiv(m:ℕ):Interior N m≃{e:Edges N m // edgeSum e=0} where
  toFun v:=⟨Fin.snoc (α:=fun _ : Fin (m+1) => ZMod N) v (-∑i,v i),by simp [edgeSum,Fin.sum_univ_castSucc]⟩
  invFun e:=Fin.init e.val
  left_inv v:=by funext i;simp [Fin.init]
  right_inv e:=by
    apply Subtype.ext
    have H:=e.property
    unfold edgeSum at H
    rw [Fin.sum_univ_castSucc] at H
    funext i
    refine Fin.lastCases ?_ (fun j↦?_) i
    · dsimp only
      rw [Fin.snoc_last]
      simp [Fin.init]
      exact neg_eq_of_add_eq_zero_right H
    · simp [Fin.init]
theorem delta_surj_zero{m:ℕ}(e:Edges N m)(H:edgeSum e=0):
    ∃v:Interior N m,edgeDelta v=e:=by
  let f:Interior N m→{e:Edges N m // edgeSum e=0}:=fun v↦⟨edgeDelta v,delta_sum_zero v⟩
  have I:Function.Injective f:=by
    intro v w E
    exact delta_injective m (congrArg Subtype.val E)
  have J:= (Finite.injective_iff_surjective_of_equiv (zeroSumEquiv (N:=N) m)).mp I
  obtain ⟨v,V⟩:=J ⟨e,H⟩
  exact ⟨v,congrArg Subtype.val V⟩
#print axioms delta_sum_zero
#print axioms delta_injective
#print axioms edgeEquivSum
#print axioms delta_surj_zero
end AdS5CFT4.Localization.CondensationSlab
