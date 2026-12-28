import AdS5CFT4.SUSY.FullMixedSUColorCut
import AdS5CFT4.SUSY.FullMixedTupleHamiltonian
/-! Original finite-color Hamiltonian on individually projected
trace-free creation words. The projected input metric is
contracted *before* the graph routing: the commutator source
annihilates each extra trace term, leaving exactly the same four
routes as for the unprojected words, now with SU creators. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open SL2Finite (Ix Mat PE color)
open scoped Classical BigOperators

private lemma sum_rotate {I W : Type*} [Fintype I] [AddCommMonoid W]
    (f : I→I→I→I→W) :
    (∑r,∑s,∑p,∑q,f r s p q) = ∑p,∑q,∑r,∑s,f r s p q := by
  calc
    _=∑rs:I×I,∑pq:I×I,f rs.1 rs.2 pq.1 pq.2 := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    _=∑pq:I×I,∑rs:I×I,f rs.1 rs.2 pq.1 pq.2 := sum_comm
    _=_ := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]

private lemma actual_source {K L N : ℕ} (u v : LPair K L) :
    contract color (Cmat (N:=N) u.1) (Cmat u.2) (Amat v.1) (Amat v.2)=
      ∑p:Ix N,∑q:Ix N,suSewCreate u p q*remove (v.2,q)*remove (v.1,p) := by
  rw [←drop_r (1/(N:ℂ)),←drop_s (1/(N:ℂ))]
  change contract color (suCreator u.1) (suCreator u.2) (Amat v.1) (Amat v.2)=_
  unfold contract
  rw [sum_rotate]
  apply LinearMap.ext
  intro w
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,Amat,suSewCreate]

/-- Contract the two projected color metrics with the actual
source, for a fixed two-slot hit, prior to summing positions. -/
lemma suHitContract {K L N : ℕ} (h : LPair K L→LPair K L→ℂ) (u : LPair K L)
    (a b : MMode K L N) (f g : Label K L→ℂ) (W : Mix K L N) :
    (∑v:LPair K L,∑p:Ix N,∑q:Ix N,
      ((-1/(2*(N:ℂ)))*h u v*(f v.1*suDelta (v.1,p) a*(g v.2*suDelta (v.2,q) b))) •
        suSewCreate u p q W) =
    ((-1/(2*(N:ℂ)))*h u (a.1,b.1)*(f a.1*g b.1)) •
        suSewCreate u a.2 b.2 W := by
  rw [sum_eq_single (a.1,b.1)]
  · simp only [suDelta_read,eq_self,ite_true]
    let c:=(-1/(2*(N:ℂ)))*h u (a.1,b.1)*(f a.1*g b.1)
    have hq (p:Ix N) : (∑q:Ix N,(PE (1/(N:ℂ)) b.2:Mat N ℂ) q.1 q.2 • suSewCreate u p q W)=
        suSewCreate u p b.2 W := by
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply] using
        congrArg (fun A:Op K L N=>A W) (suSew_q (1/(N:ℂ)) u p b.2)
    have hp : (∑p:Ix N,(PE (1/(N:ℂ)) a.2:Mat N ℂ) p.1 p.2 • suSewCreate u p b.2 W)=
        suSewCreate u a.2 b.2 W := by
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply] using
        congrArg (fun A:Op K L N=>A W) (suSew_p (1/(N:ℂ)) u a.2 b.2)
    calc
      _=c • ∑p:Ix N,(PE (1/(N:ℂ)) a.2:Mat N ℂ) p.1 p.2 •
        (∑q:Ix N,(PE (1/(N:ℂ)) b.2:Mat N ℂ) q.1 q.2 • suSewCreate u p q W) := by
        simp only [smul_sum,smul_smul]
        apply sum_congr rfl
        intro p _
        apply sum_congr rfl
        intro q _
        congr 1
        dsimp only [c]
        ring
      _=_:=by simp only [hq,hp,c]
  · intro v _ hv
    have H : v.1≠a.1 ∨ v.2≠b.1 := by
      by_contra! t
      exact hv (Prod.ext t.1 t.2)
    rcases H with H|H <;> simp [suDelta_read,H]
  · simp

private lemma pullDep {I A W : Type*} [Fintype I] [Fintype A] [AddCommMonoid W]
    {J:I→Type*} [∀ i,Fintype (J i)] (f:A→(i:I)→J i→W) :
    (∑a,∑i,∑j,f a i j)=∑i,∑j,∑a,f a i j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_comm

theorem actual_H_su_slots {K L N : ℕ} (h : LPair K L→LPair K L→ℂ) (w : Word K L N) :
    H h (suWordState w)=∑ i:Fin w.length,∑ j:Fin (w.eraseIdx i.val).length,∑u:LPair K L,
      ((-1/(2*(N:ℂ)))*h u (hitPacket w i j).1*slotPhase w i j) •
        suSewCreate u (hitPacket w i j).2.1 (hitPacket w i j).2.2
          (suWordState ((w.eraseIdx i.val).eraseIdx j.val)) := by
  rw [by_letters]
  simp only [actual_source,LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,
    actual_su_double_positions,map_sum,map_smul,smul_sum,smul_smul]
  -- Four independent sums, then the two dependent choices.
  simp_rw [pullDep (I:=Fin w.length) (J:=fun i=>Fin (w.eraseIdx i.val).length) (A:=Ix N),
    pullDep (I:=Fin w.length) (J:=fun i=>Fin (w.eraseIdx i.val).length) (A:=LPair K L)]
  -- The last four independent sums now follow the literal hits.
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro u _
  exact suHitContract h u (w.get i) ((w.eraseIdx i.val).get j)
    (fun a=>prefixSign a w i.val) (fun b=>prefixSign b (w.eraseIdx i.val) j.val)
    (suWordState ((w.eraseIdx i.val).eraseIdx j.val))

#print axioms suHitContract
#print axioms actual_H_su_slots
end AdS5CFT4.SUSY.FullMixed
