import AdS5CFT4.Perturbative.QSCHahnWalkPaths
import Mathlib.Data.Finset.Powerset

/-! Complete combinatorial census of actual closed Jacobi walks.
No root density is assumed: zero net displacement forces exactly
half of the word to be downward, so the number of even closed words
is the central binomial coefficient. Odd lengths give zero exactly. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Finset

def downs:(r:ℕ)→Word r→ℕ
  | 0, _ => 0
  | r+1, w => (if w 0 then 0 else 1)+downs r (Fin.tail w)

theorem disp_downs(r:ℕ)(w:Word r):
    disp r w=(r:ℤ)-2*(downs r w:ℤ):=by
  induction r with
  | zero=>simp [disp,downs]
  | succ r ih=>
    simp only [disp,downs,ih]
    cases H:w 0 <;> simp [H,dir] <;>omega

theorem down_le(r:ℕ)(w:Word r):downs r w≤r:=by
  induction r with
  | zero=>simp [downs]
  | succ r ih=>
    simp only [downs]
    cases H:w 0 <;> simp [H] <;>have := ih (Fin.tail w) <;>omega

def falseSet(r:ℕ)(w:Word r):Finset (Fin r):=univ.filter (fun i=>w i=false)
theorem down_count_card(r:ℕ)(w:Word r):
    downs r w=(falseSet r w).card:=by
  induction r with
  | zero=>simp [downs,falseSet]
  | succ r ih=>
    rw [downs,ih]
    unfold falseSet
    rw [Fin.card_filter_univ_succ']
    cases H:w 0 <;>simp [Fin.tail,H,add_comm] <;>congr 1 <;>ext i <;>simp

def wordOf(r:ℕ)(s:Finset (Fin r)):Word r:=fun i=>if i∈s then false else true
theorem wordOf_falseSet(r:ℕ)(w:Word r):wordOf r (falseSet r w)=w:=by
  funext i
  cases H:w i <;>simp [wordOf,falseSet,H]
theorem falseSet_wordOf(r:ℕ)(s:Finset (Fin r)):falseSet r (wordOf r s)=s:=by
  ext i
  simp [falseSet,wordOf]

def wordSetEquiv(r k:ℕ):
    {w:Word r // downs r w=k}≃{s:Finset (Fin r)//s∈univ.powersetCard k} where
  toFun w:=⟨falseSet r w.val,by
    rw [mem_powersetCard]
    exact ⟨subset_univ _,(down_count_card r w.val).symm.trans w.property⟩⟩
  invFun s:=⟨wordOf r s.val,by
    rw [down_count_card,falseSet_wordOf]
    exact (mem_powersetCard.mp s.property).2⟩
  left_inv w:=Subtype.ext (wordOf_falseSet r w.val)
  right_inv s:=Subtype.ext (falseSet_wordOf r s.val)

theorem true_down_count(r k:ℕ):
    (univ.filter (fun w:Word r=>downs r w=k)).card=Nat.choose r k:=by
  rw [←Fintype.card_subtype, Fintype.card_congr (wordSetEquiv r k)]
  simp [Fintype.card_coe,card_powersetCard]

theorem closed_word_iff(k:ℕ)(w:Word (2*k)):
    disp (2*k) w=0↔downs (2*k) w=k:=by rw [disp_downs];omega

theorem true_closed_count(k:ℕ):
    (univ.filter (fun w:Word (2*k)=>disp (2*k) w=0)).card=Nat.choose (2*k) k:=by
  simp_rw [closed_word_iff]
  exact true_down_count _ _

theorem odd_closed_impossible(k:ℕ)(w:Word (2*k+1)):disp (2*k+1) w≠0:=by
  rw [disp_downs];omega

theorem actual_odd_moment(S k:ℕ):(∑i:Fin S,(eigval S i)^(2*k+1))=0:=by
  rw [actual_closed_trace]
  simp [odd_closed_impossible]

#print axioms true_closed_count
#print axioms actual_odd_moment
end AdS5CFT4.Perturbative.QSC.Hahn
