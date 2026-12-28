import AdS5CFT4.Localization.BubbleFirstScreenADHM
/-! Stable one-dimensional double-chain ADHM data. Natural indices
0,…,m are nodes, and 0,…,m−1 are edges; outside those finite ranges
the functions a,b,g are not part of the physical data. The reachable
vertices are exactly a prefix from the high framing or a suffix from
the low framing, as proven from the actual graded stability condition. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

structure Data where
  a:ℕ → ℂ
  b:ℕ → ℂ
  ih:ℂ
  il:ℂ
  jh:ℂ
  jl:ℂ

def arrowsA(m:ℕ)(d:Data):Matrix (V m) (V m) ℂ:=fun i j=>if i.val=j.val+1 then d.a j.val else 0
def arrowsB(m:ℕ)(d:Data):Matrix (V m) (V m) ℂ:=fun i j=>if j.val=i.val+1 then d.b i.val else 0
def frameI(m:ℕ)(d:Data):Matrix (V m) W ℂ:=fun i a=>
  if i.val=endpoint m a then (if a=0 then d.ih else d.il) else 0
def frameJ(m:ℕ)(d:Data):Matrix W (V m) ℂ:=fun a i=>
  if i.val=endpoint m a then (if a=0 then d.jh else d.jl) else 0

theorem actual_reduced(m:ℕ)(d:Data):invariant (arrowsA m d) (arrowsB m d) (frameI m d) (frameJ m d):=by
  rw [actual_shape]
  unfold shape arrowsA arrowsB frameI frameJ
  repeat' apply And.intro
  all_goals intro i j H;rw [if_neg H]

theorem from_shape {m:ℕ}(A B:Matrix (V m) (V m) ℂ)(I:Matrix (V m) W ℂ)(J:Matrix W (V m) ℂ)
    (S:invariant A B I J):
    ∃d:Data,A=arrowsA m d∧B=arrowsB m d∧I=frameI m d∧J=frameJ m d:=by
  rcases (actual_shape A B I J).1 S with ⟨HA,HB,HI,HJ⟩
  let a:ℕ → ℂ:=fun j=>if H:j < m then A ⟨j+1,by omega⟩ ⟨j,by omega⟩ else 0
  let b:ℕ → ℂ:=fun j=>if H:j < m then B ⟨j,by omega⟩ ⟨j+1,by omega⟩ else 0
  let d:Data:=⟨a,b,I 0 0,I (Fin.last m) 1,J 0 0,J 1 (Fin.last m)⟩
  refine ⟨d,?_,?_,?_,?_⟩
  · ext i j
    by_cases H:i.val=j.val+1
    · have U:j.val < m:=by have:=i.isLt;omega
      simp only [arrowsA,H,if_pos,d,a,U]
      congr 1;exact Fin.val_injective H
    · simp [arrowsA,H,HA i j H]
  · ext i j
    by_cases H:j.val=i.val+1
    · have U:i.val < m:=by have:=j.isLt;omega
      simp only [arrowsB,H,if_pos,d,b,U]
      congr 1;exact Fin.val_injective H
    · simp [arrowsB,H,HB i j H]
  · ext i c
    by_cases H:i.val=endpoint m c
    · fin_cases c
      · simp only [endpoint,if_pos rfl] at H
        have E:i=0:=Fin.val_injective H
        subst i;simp [frameI,endpoint,d]
      · have E:i=Fin.last m:=by apply Fin.val_injective;simpa [endpoint] using H
        subst i;simp [frameI,endpoint,d]
    · simp [frameI,H,HI i c H]
  · ext c i
    by_cases H:i.val=endpoint m c
    · fin_cases c
      · simp only [endpoint,if_pos rfl] at H
        have E:i=0:=Fin.val_injective H
        subst i;simp [frameJ,endpoint,d]
      · have E:i=Fin.last m:=by apply Fin.val_injective;simpa [endpoint] using H
        subst i;simp [frameJ,endpoint,d]
    · simp [frameJ,H,HJ c i H]

def leftReach(d:Data)(i:ℕ):Prop:=d.ih ≠ 0 ∧ ∀j < i,d.a j ≠ 0
def rightReach(m:ℕ)(d:Data)(i:ℕ):Prop:=d.il ≠ 0 ∧ ∀j,i ≤ j → j < m → d.b j ≠ 0
def stable(m:ℕ)(d:Data):Prop:=∀i ≤ m,leftReach d i∨rightReach m d i

def gradedStable(m:ℕ)(d:Data):Prop:=
    ∀P:ℕ → Prop,(d.ih ≠ 0 → P 0) → (d.il ≠ 0 → P m) → 
      (∀j < m,d.a j ≠ 0 → P j → P (j+1)) → 
      (∀j < m,d.b j ≠ 0 → P (j+1) → P j) → ∀i ≤ m,P i

theorem left_mono {d:Data}{i j:ℕ}(I:i ≤ j):leftReach d j → leftReach d i:=by
  rintro ⟨H,A⟩
  exact ⟨H,fun k K=>A k (K.trans_le I)⟩

theorem right_mono {m:ℕ}{d:Data}{i j:ℕ}(I:i ≤ j):rightReach m d i → rightReach m d j:=by
  rintro ⟨H,B⟩
  exact ⟨H,fun k K M=>B k (I.trans K) M⟩

theorem left_step {d:Data}{i:ℕ}(H:leftReach d i)(A:d.a i ≠ 0):
    leftReach d (i+1):=by
  refine ⟨H.1,?_⟩
  intro j J
  by_cases E:j=i
  · simpa [E] using A
  · exact H.2 j (by omega)

theorem right_step {m:ℕ}{d:Data}{i:ℕ}(H:rightReach m d (i+1))(B:d.b i ≠ 0):
    rightReach m d i:=by
  refine ⟨H.1,?_⟩
  intro j J M
  by_cases E:j=i
  · simpa [E] using B
  · exact H.2 j (by omega) M

theorem actual_stability(m:ℕ)(d:Data):gradedStable m d ↔ stable m d:=by
  constructor
  · intro S
    apply S (fun i=>leftReach d i∨rightReach m d i)
    · intro H;left;exact ⟨H,fun j J=>False.elim (by omega)⟩
    · intro H;right;exact ⟨H,fun j J M=>False.elim (by omega)⟩
    · intro j J A P;exact P.elim (fun L=>Or.inl (left_step L A)) (fun R=>Or.inr (right_mono (by omega) R))
    · intro j J B P;exact P.elim (fun L=>Or.inl (left_mono (by omega) L)) (fun R=>Or.inr (right_step R B))
  · intro S P IH IL A B i I
    have L:∀j ≤ m,leftReach d j → P j:=by
      intro j
      induction j with
      | zero=>intro _ H;exact IH H.1
      | succ j IHj=>
        intro J H
        exact A j (by omega) (H.2 j (by omega)) (IHj (by omega) (left_mono (by omega) H))
    have R:∀j ≤ m,rightReach m d (m-j) → P (m-j):=by
      intro j
      induction j with
      | zero=>intro _ H;simpa using IL H.1
      | succ j IHj=>
        intro J H
        have K:m-(j+1) < m:=by omega
        have E:m-(j+1)+1=m-j:=by omega
        have HH:rightReach m d (m-j):=right_mono (by omega) H
        have T:=B (m-(j+1)) K (H.2 _ le_rfl K)
        rw [E] at T
        exact T (IHj (by omega) HH)
    rcases S i I with A1|B1
    · exact L i I A1
    · have E:m-(m-i)=i:=by omega
      have J:=R (m-i) (by omega)
      rw [E] at J;exact J B1

#print axioms from_shape
#print axioms actual_stability
end AdS5CFT4.Localization.BubbleFirstScreen
end
