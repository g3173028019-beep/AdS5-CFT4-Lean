import AdS5CFT4.Perturbative.FermionHexagonLocalR
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots

/-! Arbitrary actual domain-wall lattice, not a prescribed rational
answer. Clear one common denominator per vertex as in Fig.6.
Treat the last vertical plus root as a polynomial variable.
Every original admissible boundary configuration has a 0→1 flip
on the rightmost column. At that vertex the numerator is independent
of the plus root. The true partition numerator consequently has
degree at most N−1; this is the relevant interpolation bound for
the finite-coupling factorization (global swaps/freezing separate). -/
noncomputable section
open Classical
namespace AdS5CFT4.Perturbative.FermionHexagon
open Finset Polynomial

def pnum(u:Rap)(vm:ℂ)(vp:ℂ[X]):Pair→Pair→ℂ[X]
  | ⟨false,false⟩,⟨false,false⟩=>vp-C u.xm
  | ⟨true,false⟩,⟨true,false⟩=>C (vm-u.xm)
  | ⟨false,true⟩,⟨true,false⟩=>C (u.xp-u.xm)
  | ⟨false,true⟩,⟨false,true⟩=>vp-C u.xp
  | ⟨true,false⟩,⟨false,true⟩=>vp-C vm
  | ⟨true,true⟩,⟨true,true⟩=>C (u.xp-vm)
  | _,_=>0

theorem pnum_eval(u:Rap)(vm x:ℂ)(vp:ℂ[X])(o i:Pair):
    (pnum u vm vp o i).eval x=num u ⟨vp.eval x,vm⟩ o i:=by
  rcases o with ⟨a,b⟩
  rcases i with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [pnum,num]

theorem pnum_degree(u:Rap)(vm:ℂ)(vp:ℂ[X])(o i:Pair)(d:ℕ)(H:vp.natDegree≤d):
    (pnum u vm vp o i).natDegree≤d:=by
  rcases o with ⟨a,b⟩
  rcases i with ⟨c,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> simp [pnum]
  all_goals exact H

abbrev Edges(n:ℕ):=(Fin n→Fin (n+1)→Bool)×(Fin (n+1)→Fin n→Bool)

def boundary{n:ℕ}(e:Edges n):Prop:=
  (∀ i,e.1 i 0=true ∧ e.1 i (Fin.last n)=false) ∧
  (∀ j,e.2 0 j=false ∧ e.2 (Fin.last n) j=true)

def outgoing{n:ℕ}(e:Edges n)(i j:Fin n):Pair:=
  (e.1 i j.succ,e.2 i.succ j)
def incoming{n:ℕ}(e:Edges n)(i j:Fin n):Pair:=
  (e.1 i j.castSucc,e.2 i.castSucc j)

def vpPoly{n:ℕ}(vs:Fin (n+1)→Rap)(j:Fin (n+1)):ℂ[X]:=
  if j=Fin.last n then X else C (vs j).xp

def cellPoly{n:ℕ}(us vs:Fin (n+1)→Rap)(e:Edges (n+1))(i j:Fin (n+1)):ℂ[X]:=
  pnum (us i) (vs j).xm (vpPoly vs j) (outgoing e i j) (incoming e i j)

def rowPoly{n:ℕ}(us vs:Fin (n+1)→Rap)(e:Edges (n+1))(i:Fin (n+1)):ℂ[X]:=
  ∏ j,cellPoly us vs e i j

def configPoly{n:ℕ}(us vs:Fin (n+1)→Rap)(e:Edges (n+1)):ℂ[X]:=
  if boundary e then ∏ i,rowPoly us vs e i else 0

def gridPoly{n:ℕ}(us vs:Fin (n+1)→Rap):ℂ[X]:=
  ∑ e:Edges (n+1),configPoly us vs e

def actualGridNum{n:ℕ}(us vs:Fin (n+1)→Rap):ℂ:=
  ∑ e:Edges (n+1),if boundary e then
    ∏ i,∏ j,num (us i) (vs j) (outgoing e i j) (incoming e i j) else 0

theorem grid_eval{n:ℕ}(us vs:Fin (n+1)→Rap):
    (gridPoly us vs).eval (vs (Fin.last n)).xp=actualGridNum us vs:=by
  unfold gridPoly actualGridNum
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro e _
  unfold configPoly rowPoly cellPoly
  split_ifs
  · simp_rw [eval_prod,pnum_eval]
    apply prod_congr rfl;intro i _
    apply prod_congr rfl;intro j _
    have E:(vpPoly vs j).eval (vs (Fin.last n)).xp=(vs j).xp:=by
      unfold vpPoly
      split_ifs with H
      · subst j;simp
      · simp
    rw [E]
  · simp

theorem cell_bound{n:ℕ}(us vs:Fin (n+1)→Rap)(e:Edges (n+1))(i j:Fin (n+1)):
    (cellPoly us vs e i j).natDegree ≤ (if j=Fin.last n then 1 else 0):=by
  unfold cellPoly
  apply pnum_degree
  unfold vpPoly
  split_ifs <;> simp

theorem row_bound{n:ℕ}(us vs:Fin (n+1)→Rap)(e:Edges (n+1))(i:Fin (n+1)):
    (rowPoly us vs e i).natDegree≤1:=by
  unfold rowPoly
  apply (natDegree_prod_le _ _).trans
  calc
    _≤∑ j:Fin (n+1),if j=Fin.last n then (1:ℕ) else 0:=sum_le_sum (fun j _=>cell_bound us vs e i j)
    _=1:=by simp

theorem adjacent_flip(n:ℕ)(w:Fin (n+2)→Bool)(B:w 0=false)(T:w (Fin.last (n+1))=true):
    ∃ i:Fin (n+1),w i.castSucc=false ∧ w i.succ=true:=by
  by_contra H
  have E(k:Fin (n+2)):w k=false:=by
    induction k using Fin.induction with
    | zero=>exact B
    | succ i IH=>
      cases h:w i.succ with
      | false=>rfl
      | true=>exact (H ⟨i,IH,h⟩).elim
  rw [E] at T
  contradiction

theorem special_row_degree{n:ℕ}(us vs:Fin (n+1)→Rap)(e:Edges (n+1))(B:boundary e)
    (i:Fin (n+1))(P:e.2 i.castSucc (Fin.last n)=false)
    (Q:e.2 i.succ (Fin.last n)=true):
    (rowPoly us vs e i).natDegree=0:=by
  apply Nat.eq_zero_of_le_zero
  unfold rowPoly
  apply (natDegree_prod_le _ _).trans
  apply Nat.le_of_eq
  apply sum_eq_zero
  intro j _
  by_cases H:j=Fin.last n
  · subst j
    unfold cellPoly outgoing incoming
    rw [show (Fin.last n).succ=Fin.last (n+1) by ext;simp,(B.1 i).2,P,Q]
    cases e.1 i (Fin.last n).castSucc <;> simp [pnum]
  · exact Nat.eq_zero_of_le_zero (by simpa [H] using cell_bound us vs e i j)

theorem actual_grid_degree{n:ℕ}(us vs:Fin (n+1)→Rap):
    (gridPoly us vs).natDegree≤n:=by
  unfold gridPoly
  apply natDegree_sum_le_of_forall_le
  intro e _
  unfold configPoly
  split_ifs with B
  · obtain ⟨i,P,Q⟩:=adjacent_flip n (fun t=>e.2 t (Fin.last n)) (B.2 _).1 (B.2 _).2
    apply (natDegree_prod_le _ _).trans
    calc
      _≤∑ j:Fin (n+1),if j=i then (0:ℕ) else 1:=by
        apply sum_le_sum
        intro j _
        by_cases H:j=i
        · subst j;rw [if_pos rfl,special_row_degree us vs e B i P Q]
        · rw [if_neg H];exact row_bound us vs e j
      _=n:=by
        calc
          _=∑ j∈univ.erase i,(1:ℕ):=by
            rw [←sum_erase_add _ _ (mem_univ i)]
            simp only [if_pos rfl,ite_true,add_zero]
            apply sum_congr rfl
            intro j J
            rw [if_neg (ne_of_mem_erase J)]
          _=n:=by simp
  · simp

-- Candidate dictated by the frozen and exchange recurrences of Eq3.10.
-- The prefactor K consists entirely of roots other than the last
-- vertical plus root; recursion values themselves remain separate.
def candidatePoly{n:ℕ}(K:ℂ)(vs:Fin (n+1)→Rap):ℂ[X]:=
  C K*∏ i:Fin n,(X-C (vs i.castSucc).xm)

theorem candidate_degree{n:ℕ}(K:ℂ)(vs:Fin (n+1)→Rap):
    (candidatePoly K vs).natDegree≤n:=by
  unfold candidatePoly
  apply (natDegree_mul_le).trans
  simp only [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  simp

theorem actual_interpolation_unique{n:ℕ}(us vs:Fin (n+1)→Rap)(K:ℂ)
    (H:Function.Injective (fun i=>(us i).xp))
    (P:∀ i,(gridPoly us vs).eval (us i).xp=(candidatePoly K vs).eval (us i).xp):
    gridPoly us vs=candidatePoly K vs:=by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ H P
  simp only [Fintype.card_fin]
  exact lt_of_le_of_lt (max_le (actual_grid_degree us vs) (candidate_degree K vs))
    (Nat.lt_succ_self n)

#print axioms actual_interpolation_unique
#print axioms grid_eval
#print axioms actual_grid_degree
end AdS5CFT4.Perturbative.FermionHexagon
