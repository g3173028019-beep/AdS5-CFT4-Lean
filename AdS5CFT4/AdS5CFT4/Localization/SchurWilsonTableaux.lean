import AdS5CFT4.Localization.AnisotropicWilsonPolynomial
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
/-! # Genuine semistandard Young tableaux for arbitrary finite rank
The diagram is specified by its nonincreasing column heights h_j≤N.
A tableau has one actual color per cell, strict columns and weak rows.
Its finite character sum has the actual color occurrence weight.
Using intersections of two columns, rather than a fitted list of
weights, proves the maximal squared norm is the highest weight's. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.SchurWilsonTableaux

def Cell{c:ℕ}(h:Fin c→ℕ):=Σj:Fin c,Fin (h j)

instance {c:ℕ}(h:Fin c→ℕ):Fintype (Cell h):=by unfold Cell;infer_instance

def strictCol{c N:ℕ}{h:Fin c→ℕ}(f:Cell h→Fin N):Prop:=
  ∀(j:Fin c)(a b:Fin (h j)),a.val<b.val→f ⟨j,a⟩<f ⟨j,b⟩

def weakRow{c N:ℕ}{h:Fin c→ℕ}(f:Cell h→Fin N):Prop:=
  ∀(a b:Cell h),a.1<b.1→a.2.val=b.2.val→f a≤f b

def Tableau{c:ℕ}(h:Fin c→ℕ)(N:ℕ):= {f:Cell h→Fin N // strictCol f ∧ weakRow f}

instance {c:ℕ}(h:Fin c→ℕ)(N:ℕ):Fintype (Tableau h N):=by
  unfold Tableau
  exact Fintype.ofFinite _

def highest{c N:ℕ}(h:Fin c→ℕ)(H:∀j,h j≤N):Tableau h N:=
  ⟨fun a↦⟨a.2.val,a.2.isLt.trans_le (H a.1)⟩,by
    constructor
    · intro j a b K;exact K
    · intro a b _ K;exact K.le⟩

theorem column_injective{c N:ℕ}{h:Fin c→ℕ}(f:Tableau h N)(j:Fin c):
    Function.Injective (fun i:Fin (h j)↦f.val ⟨j,i⟩):=by
  intro a b E
  rcases lt_trichotomy a b with H|H|H
  · exact False.elim ((ne_of_lt (f.prop.1 j a b H)) E)
  · exact H
  · exact False.elim ((ne_of_lt (f.prop.1 j b a H)) E.symm)

def column{c N:ℕ}{h:Fin c→ℕ}(f:Tableau h N)(j:Fin c):Finset (Fin N):=
  (univ:Finset (Fin (h j))).image (fun i↦f.val ⟨j,i⟩)

theorem column_card{c N:ℕ}{h:Fin c→ℕ}(f:Tableau h N)(j:Fin c):(column f j).card=h j:=by
  rw [column,card_image_of_injective _ (column_injective f j),card_univ,Fintype.card_fin]

theorem highest_col{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(j:Fin c)(i:Fin N):
    i∈column (highest h H) j↔i.val<h j:=by
  unfold column
  rw [mem_image]
  constructor
  · rintro ⟨a,_,A⟩
    have E:i.val=a.val:=congrArg Fin.val A.symm
    rw [E];exact a.isLt
  · intro K
    refine ⟨⟨i.val,K⟩,mem_univ _,?_⟩
    apply Fin.ext;rfl

def indicator{N:ℕ}(s:Finset (Fin N))(i:Fin N):ℝ:=if i∈s then 1 else 0

def weight{c N:ℕ}{h:Fin c→ℕ}(f:Tableau h N):cartan N:=
  fun i↦∑j:Fin c,indicator (column f j) i

theorem column_occurrence{c N:ℕ}{h:Fin c→ℕ}(f:Tableau h N)(j:Fin c)(i:Fin N):
    indicator (column f j) i=∑a:Fin (h j),if f.val ⟨j,a⟩=i then (1:ℝ) else 0:=by
  classical
  unfold indicator
  by_cases H:i∈column f j
  · obtain ⟨a,_,A⟩:=mem_image.mp H
    rw [if_pos H,sum_eq_single a]
    · rw [if_pos A]
    · intro b _ B
      rw [if_neg (fun D↦B (column_injective f j (D.trans A.symm)))]
    · simp
  · rw [if_neg H]
    apply Eq.symm
    apply sum_eq_zero
    intro a A
    rw [if_neg (fun B↦H (mem_image.mpr ⟨a,A,B⟩))]

theorem literal_weight{c N:ℕ}{h:Fin c→ℕ}(f:Tableau h N)(i:Fin N):
    weight f i=∑a:Cell h,if f.val a=i then (1:ℝ) else 0:=by
  unfold weight
  simp_rw [column_occurrence]
  change _=∑a:(Σj:Fin c,Fin (h j)),if f.val a=i then (1:ℝ) else 0
  rw [Fintype.sum_sigma]

theorem intersection_indicator{N:ℕ}(s t:Finset (Fin N)):
    ∑i:Fin N,indicator s i*indicator t i=((s∩t).card:ℝ):=by
  classical
  simp_rw [indicator,show ∀i:Fin N,
    (if i∈s then (1:ℝ) else 0)*(if i∈t then 1 else 0)=if i∈s∩t then 1 else 0 by
      intro i;by_cases A:i∈s <;> by_cases B:i∈t <;> simp [A,B]]
  rw [←Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have Z:(univ:Finset (Fin N)).filter (fun x↦x∈s ∧ x∈t)=s∩t:=by ext i;simp
  simp [Z]

theorem weight_length{c N:ℕ}{h:Fin c→ℕ}(f:Tableau h N):
    AnisotropicWilson.lengthSq (weight f)=∑j:Fin c,∑k:Fin c,((column f j∩column f k).card:ℝ):=by
  unfold AnisotropicWilson.lengthSq weight
  simp_rw [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact intersection_indicator _ _

theorem intersection_max{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(f:Tableau h N)(j k:Fin c):
    (column f j∩column f k).card≤(column (highest h H) j∩column (highest h H) k).card:=by
  rcases le_total (h j) (h k) with A|A
  · have S:column (highest h H) j⊆column (highest h H) k:=by
      intro i I
      exact (highest_col H k i).mpr ((highest_col H j i).mp I |>.trans_le A)
    rw [inter_eq_left.mpr S,column_card]
    exact (card_le_card inter_subset_left).trans_eq (column_card f j)
  · have S:column (highest h H) k⊆column (highest h H) j:=by
      intro i I
      exact (highest_col H j i).mpr ((highest_col H k i).mp I |>.trans_le A)
    rw [inter_eq_right.mpr S,column_card]
    exact (card_le_card inter_subset_right).trans_eq (column_card f k)

theorem weight_le_highest{c N:ℕ}{h:Fin c→ℕ}(H:∀j,h j≤N)(f:Tableau h N):
    AnisotropicWilson.lengthSq (weight f)≤AnisotropicWilson.lengthSq (weight (highest h H)):=by
  rw [weight_length,weight_length]
  exact sum_le_sum (fun j _↦sum_le_sum (fun k _↦by exact_mod_cast intersection_max H f j k))

theorem total_weight{c N:ℕ}{h:Fin c→ℕ}(f:Tableau h N):∑i,weight f i=∑j:Fin c,(h j:ℝ):=by
  simp_rw [weight]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have E:∑i:Fin N,indicator (column f j) i=((column f j).card:ℝ):=by
    simpa [indicator,Finset.inter_self] using intersection_indicator (column f j) (column f j)
  rw [E,column_card]

#print axioms literal_weight
#print axioms weight_le_highest
#print axioms total_weight
end AdS5CFT4.Localization.SchurWilsonTableaux
