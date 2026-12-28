import AdS5CFT4.Perturbative.QSCHahnNoncompactPhase
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Max
/-! # Noncompact twist-two consecutive half-integers and unique real branch
The actual reciprocal-scattering phase has a PLUS sum. Strict monotonicity
and its exact finite self-excluded interval leave precisely the n allowed
half-integer quantum numbers for n ordered roots. A max-difference
argument establishes global uniqueness of the real equations on a
specified branch (no unsupported sign choice for a compact model). -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Finset
open scoped BigOperators

theorem sl2Phase_strict {n:ℕ}(r:Fin n→ℝ):StrictMono (sl2Phase r):=by
  intro x y H
  rw [sl2Phase_arctan,sl2Phase_arctan]
  have A:=Real.arctan_strictMono (show 2*x<2*y by linarith)
  have B:∑j:Fin n,Real.arctan (x-r j)≤∑j:Fin n,Real.arctan (y-r j):=
    sum_le_sum (fun j _=>Real.arctan_mono (by linarith))
  linarith

theorem sl2Phase_interval {M:ℕ}(r:Fin (2*M)→ℝ)(i:Fin (2*M)):
    -π*((M:ℝ)+1/2)<sl2Phase r (r i)∧sl2Phase r (r i)<π*((M:ℝ)+1/2):=by
  have M0:1≤2*M:=by have:=i.isLt;omega
  rw [sl2Phase_arctan,←sum_erase_add univ (fun j=>Real.arctan (r i-r j)) (mem_univ i),
    sub_self,Real.arctan_zero,add_zero]
  have A:∑j∈(univ.erase i:Finset (Fin (2*M))),Real.arctan (r i-r j)≤((2*M-1:ℕ):ℝ)*(π/2):=by
    calc
      _≤∑j∈(univ.erase i:Finset (Fin (2*M))),π/2:=
        sum_le_sum (fun j _=>(Real.arctan_lt_pi_div_two _).le)
      _=_:=by rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
  have B:((2*M-1:ℕ):ℝ)*(-(π/2))≤∑j∈(univ.erase i:Finset (Fin (2*M))),Real.arctan (r i-r j):=by
    calc
      _=∑j∈(univ.erase i:Finset (Fin (2*M))),-(π/2):=by
        rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
      _≤_:=sum_le_sum (fun j _=>(Real.neg_pi_div_two_lt_arctan _).le)
  rw [Nat.cast_sub M0] at A B
  push_cast at A B
  constructor
  · nlinarith [Real.neg_pi_div_two_lt_arctan (2*r i)]
  · nlinarith [Real.arctan_lt_pi_div_two (2*r i)]

theorem half_integer_range {M:ℕ}{r:Fin (2*M)→ℝ}{i:Fin (2*M)}{m:ℤ}
    (H:sl2Phase r (r i)=π*((m:ℝ)+1/2)):-(M:ℤ)≤m∧m<(M:ℤ):=by
  obtain ⟨L,U⟩:=sl2Phase_interval r i
  rw [H] at L U
  have E:π*(-(M:ℝ)-1/2)<π*((m:ℝ)+1/2):=by linarith
  have X:= (mul_lt_mul_iff_right₀ Real.pi_pos).mp E
  have Y:= (mul_lt_mul_iff_right₀ Real.pi_pos).mp U
  have X':(-(M:ℤ)-1:ℤ)<m:=by exact_mod_cast (show -(M:ℝ)-1<(m:ℝ) by linarith)
  have Y':m<(M:ℤ):=by exact_mod_cast (show (m:ℝ)<(M:ℝ) by linarith)
  exact ⟨by omega,Y'⟩

theorem consecutive_branch {M:ℕ}(r:Fin (2*M)→ℝ)(R:StrictMono r)
    (H:∀i,noncompactRational r i):
    ∀i,sl2Phase r (r i)=π*((i.val:ℝ)-(M:ℝ)+1/2):=by
  choose m hm using (fun i=>noncompact_half_integer r i (H i))
  have B:∀i,-(M:ℤ)≤m i∧m i<(M:ℤ):=fun i=>half_integer_range (hm i)
  have S:StrictMono m:=by
    intro i j L
    have E:=sl2Phase_strict r (R L)
    rw [hm i,hm j] at E
    have J: (m i:ℝ)+1/2<(m j:ℝ)+1/2:=(mul_lt_mul_iff_right₀ Real.pi_pos).mp E
    exact_mod_cast (show (m i:ℝ)<(m j:ℝ) by linarith)
  let b:Fin (2*M)→Fin (2*M):=fun i=>⟨(m i+(M:ℤ)).toNat,by have K:=B i;omega⟩
  have Bmono:StrictMono b:=by
    intro i j L
    have K:=S L
    have A:=B i
    have D:=B j
    change (m i+(M:ℤ)).toNat<(m j+(M:ℤ)).toNat
    omega
  have E:b=id:=Bmono.eq_id
  intro i
  have Z:=congrArg Fin.val (congrFun E i)
  change (m i+(M:ℤ)).toNat=i.val at Z
  have A:=B i
  have W:m i=(i.val:ℤ)-(M:ℤ):=by omega
  have X:(m i:ℝ)=(i.val:ℝ)-(M:ℝ):=by exact_mod_cast W
  rw [hm i,X]

/-- Strict maximum-difference comparison: the positive real bare term
and each noncompact scattering term preserve the ordering. -/
theorem phase_max_compare {n:ℕ}(r s:Fin n→ℝ)(i:Fin n)
    (L:∀j,r j-s j≤r i-s i)(H:s i<r i):
    sl2Phase s (s i)<sl2Phase r (r i):=by
  rw [sl2Phase_arctan,sl2Phase_arctan]
  have A:=Real.arctan_strictMono (show 2*s i<2*r i by linarith)
  have B:∑j:Fin n,Real.arctan (s i-s j)≤∑j:Fin n,Real.arctan (r i-r j):=
    sum_le_sum (fun j _=>Real.arctan_mono (by linarith [L j]))
  linarith

theorem phase_order_compare {n:ℕ}(r s:Fin n→ℝ)
    (H:∀i,sl2Phase r (r i)≤sl2Phase s (s i)):∀i,r i≤s i:=by
  intro i
  by_contra! E
  obtain ⟨j,_,L⟩:=exists_max_image (univ:Finset (Fin n)) (fun k=>r k-s k) ⟨i,mem_univ i⟩
  have A:∀k,r k-s k≤r j-s j:=fun k=>L k (mem_univ k)
  have B:s j<r j:=by linarith [A i]
  exact (not_lt_of_ge (H j)) (phase_max_compare r s j A B)

theorem real_branch_unique {n:ℕ}(r s:Fin n→ℝ)
    (H:∀i,sl2Phase r (r i)=sl2Phase s (s i)):r=s:=by
  funext i
  exact le_antisymm (phase_order_compare r s (fun j=>(H j).le) i)
    (phase_order_compare s r (fun j=>(H j).ge) i)

theorem actual_consecutive_branch(M:ℕ):
    ∀i:Fin (2*M),sl2Phase (rootOrder (2*M)) (rootOrder (2*M) i)=
      π*((i.val:ℝ)-(M:ℝ)+1/2):=
  consecutive_branch _ (rootOrder_strict _) (actual_noncompact_rational _)

theorem actual_unique_ordered_real_solution(M:ℕ)(r:Fin (2*M)→ℝ)
    (S:StrictMono r)(H:∀i,noncompactRational r i): r=rootOrder (2*M):=by
  apply real_branch_unique
  intro i
  rw [consecutive_branch r S H i,actual_consecutive_branch M i]

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.consecutive_branch
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.real_branch_unique
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_unique_ordered_real_solution
