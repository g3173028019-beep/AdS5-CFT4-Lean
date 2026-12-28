import AdS5CFT4.Localization.WallLineAlternant
/-! The actual hyperbolic Weyl denominator is anti-periodic under
each cross-cut root of a minuscule imaginary Cartan translation.
There are exactly |S|(N-|S|) such unordered roots. -/
noncomputable section
open Finset Real
open scoped Classical
namespace AdS5CFT4.Localization.WallLine
def cut{n:ℕ}(S:Finset (Fin n))(i j:Fin n):Prop:=
  (i∈S ∧ j∉S)∨(i∉S ∧ j∈S)
def crossing{n:ℕ}(S:Finset (Fin n)):Finset (Fin n×Fin n):=
  univ.filter fun p↦p.1<p.2 ∧ cut S p.1 p.2
def oriented{n:ℕ}(S:Finset (Fin n)):Finset (Fin n×Fin n):=
  S ×ˢ (univ\S)
def sortPair{n:ℕ}(p:Fin n×Fin n):Fin n×Fin n:=
  if p.1<p.2 then p else p.swap
def orientPair{n:ℕ}(S:Finset (Fin n))(p:Fin n×Fin n):Fin n×Fin n:=
  if p.1∈S then p else p.swap
lemma mem_crossing{n:ℕ}(S:Finset (Fin n))(i j:Fin n):
    (i,j)∈crossing S ↔ i<j ∧ cut S i j:=by simp [crossing]
lemma mem_oriented{n:ℕ}(S:Finset (Fin n))(i j:Fin n):
    (i,j)∈oriented S ↔ i∈S ∧ j∉S:=by simp [oriented]
theorem crossing_card{n:ℕ}(S:Finset (Fin n)):
    (crossing S).card=S.card*(n-S.card):=by
  have Q:(crossing S).card=(oriented S).card:=by
    apply card_bij' (fun p _↦orientPair S p) (fun p _↦sortPair p)
    · rintro ⟨i,j⟩ H
      obtain ⟨L,C⟩:= (mem_crossing S i j).mp H
      rcases C with C|C
      · simp [orientPair,C.1,mem_oriented,C.2]
      · simp [orientPair,C.1,mem_oriented,C.2]
    · rintro ⟨i,j⟩ H
      obtain ⟨I,J⟩:=(mem_oriented S i j).mp H
      have NE:i≠j:=fun h↦J (h ▸ I)
      rcases lt_or_gt_of_ne NE with L|L
      · simp [sortPair,L,mem_crossing,cut,I,J]
      · simp [sortPair,not_lt.mpr L.le,L,mem_crossing,cut,I,J]
    · rintro ⟨i,j⟩ H
      obtain ⟨L,C⟩:=(mem_crossing S i j).mp H
      rcases C with C|C
      · simp [orientPair,sortPair,C.1,L]
      · simp [orientPair,sortPair,C.1,not_lt.mpr L.le]
    · rintro ⟨i,j⟩ H
      obtain ⟨I,J⟩:=(mem_oriented S i j).mp H
      by_cases L:i<j
      · simp [sortPair,orientPair,L,I]
      · simp [sortPair,orientPair,L,J]
  rw [Q]
  simp [oriented,card_sdiff]

def cutSign{n:ℕ}(S:Finset (Fin n))(i j:Fin n):ℂ:=
  if cut S i j then -1 else 1
def root{n:ℕ}(b:V n)(i j:Fin n):ℂ:=
  2*Complex.sinh ((Real.pi:ℂ)*(b j-b i))
def denC{n:ℕ}(b:V n):ℂ:=∏i,∏j∈(univ.filter fun j↦i<j),root b i j
lemma sinh_sub_pi (z:ℂ):Complex.sinh (z-(Real.pi:ℂ)*Complex.I)=-Complex.sinh z:=by
  have H:=Complex.sinh_add_pi_mul_I (z-(Real.pi:ℂ)*Complex.I)
  rw [sub_add_cancel] at H
  rw [H,neg_neg]

theorem root_shift{n:ℕ}(b:V n)(S:Finset (Fin n))(i j:Fin n):
    root (shifted b S) i j=cutSign S i j*root b i j:=by
  have Q:shifted b S j-shifted b S i=
      (b j-b i)+Complex.I*((if j∈S then 1 else 0)-(if i∈S then 1 else 0)):=by
    unfold shifted weight
    ring
  unfold root cutSign cut
  rw [Q,mul_add]
  by_cases A:i∈S <;> by_cases B:j∈S <;> simp [A,B]
  rw [←sub_eq_add_neg,sinh_sub_pi]
  ring

lemma product_sign{n:ℕ}(S:Finset (Fin n)):
    (∏i,∏j∈(univ.filter fun j↦i<j),cutSign S i j)=(-1:ℂ)^(S.card*(n-S.card)):=by
  rw [←crossing_card S]
  unfold crossing
  calc
    _ = ∏i:Fin n,∏j:Fin n,if i<j then cutSign S i j else 1 :=by
      apply prod_congr rfl
      intro i _
      rw [prod_filter]
    _ = ∏p:Fin n×Fin n,if p.1<p.2 ∧ cut S p.1 p.2 then (-1:ℂ) else 1 :=by
      rw [←univ_product_univ,prod_product]
      apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro j _
      unfold cutSign
      by_cases L:i<j <;> by_cases H:cut S i j <;> simp [L,H]
    _ = _ :=by rw [←prod_filter,prod_const]

theorem den_shift{n:ℕ}(b:V n)(S:Finset (Fin n)):
    denC (shifted b S)=(-1:ℂ)^(S.card*(n-S.card))*denC b:=by
  unfold denC
  simp_rw [root_shift,prod_mul_distrib]
  rw [product_sign]
#print axioms crossing_card
#print axioms den_shift
end AdS5CFT4.Localization.WallLine
