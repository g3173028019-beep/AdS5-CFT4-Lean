import AdS5CFT4.SUSY.FullMixedColorRoutingGraph
/-! Actual finite-color summation for the join/split routing.
At a coincident original target slot there is a free old color
sum, giving N exactly. Otherwise the constraint fixes that old
color uniquely. This uses collision-safe finite bijections. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped Classical BigOperators

def exchangeCoord {m N : ℕ} (r : Fin m) :
    ((Fin m→Fin N)×Fin N) ≃ ((Fin m→Fin N)×Fin N) where
  toFun p := (Function.update p.1 r p.2,p.1 r)
  invFun p := (Function.update p.1 r p.2,p.1 r)
  left_inv p := by
    apply Prod.ext
    · funext i; by_cases H:i=r <;> simp [Function.update,H]
    · simp
  right_inv p := by
    apply Prod.ext
    · funext i; by_cases H:i=r <;> simp [Function.update,H]
    · simp

lemma update_restore {m N : ℕ} (r : Fin m) (c : Fin m→Fin N) (z : Fin N) :
    Function.update (Function.update c r z) r (c r)=c := by
  funext i
  by_cases H:i=r <;> simp [Function.update,H]

theorem exact_replace_sum {m N : ℕ} {W : Type*} [AddCommMonoid W]
    (r t : Fin m) (F : (Fin m→Fin N)→W) :
    (∑ c : Fin m→Fin N,if c r=c t then ∑ z : Fin N,F (Function.update c r z) else 0) =
      if r=t then N • (∑ c,F c) else ∑ c,F c := by
  let g := fun p : (Fin m→Fin N)×Fin N =>
    if p.1 r=p.1 t then F (Function.update p.1 r p.2) else 0
  calc
    _=∑p,g p:=by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      by_cases H:c r=c t <;> simp [g,H]
    _=∑p,g (exchangeCoord r p) := (Equiv.sum_comp (exchangeCoord r) g).symm
    _=∑c : Fin m→Fin N,∑ z : Fin N,
      if z=Function.update c r z t then F c else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro z _
      simp only [g,exchangeCoord,Equiv.coe_fn_mk,Function.update_self,update_restore]
    _=_:=by
      by_cases H:r=t
      · subst t
        simp [Finset.sum_const,Fintype.card_fin,Finset.smul_sum]
      · simp [H,Function.update_of_ne (Ne.symm H),Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem actual_join_sum {m N : ℕ} {W : Type*} [AddCommMonoid W]
    (π : Equiv.Perm (Fin m)) (r s : Fin m) (hr : r≠s) (F : ColorTable m N→W) :
    (∑ c : Fin m→Fin N,if c r=c (π s) then ∑ z : Fin N,F (joinEdges π c r s z) else 0)=
      if r=π s then N • (∑ c,F (edgeTable (joinTarget π r s) c)) else
        ∑ c,F (edgeTable (joinTarget π r s) c) := by
  calc
    _= ∑ c:Fin m→Fin N,if c r=c (π s) then
         ∑ z:Fin N,F (edgeTable (joinTarget π r s) (Function.update c r z)) else 0 := by
      apply sum_congr rfl
      intro c _
      by_cases h:c r=c (π s)
      · simp only [h,if_pos]
        apply sum_congr rfl
        intro z _
        rw [actual_join_edges π c r s z hr h]
      · simp [h]
    _= _ := exact_replace_sum r (π s) (fun c=>F (edgeTable (joinTarget π r s) c))

theorem actual_cross_sum {m N : ℕ} {W : Type*} [AddCommMonoid W]
    (π : Equiv.Perm (Fin m)) (r s : Fin m) (hr : r≠s) (F : ColorTable m N→W) :
    (∑ c : Fin m→Fin N,F (crossEdges π c r s))=∑ c,F (edgeTable (crossTarget π r s) c) := by
  simp_rw [actual_cross_edges π _ r s hr]

#print axioms exact_replace_sum
#print axioms actual_join_sum
end AdS5CFT4.SUSY.FullMixed
