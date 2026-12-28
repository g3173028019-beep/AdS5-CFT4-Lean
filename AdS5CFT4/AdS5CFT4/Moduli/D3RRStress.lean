import AdS5CFT4.Moduli.D3RRHodge

/-! The 10d source F_MPQRS F_N{}^PQRS/96. The contraction of two
interior products uses the full inverse four-form metric. In sorted
exterior components each distinct 4-tuple occurs in 4! orders in the
raw component contraction, with the two permutation signs cancelling. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.RR
open Finset BigOperators
def insSign (i:IX) (J:Sub 4) : ℤ := (-1)^(J.1.filter (fun j ↦ j < i)).card
def block (i:IX) : Finset IX := if i∈aSet then aSet else sSet
def omitted (i:IX) : Sub 4 := ⟨(block i).erase i,by
  have h:∀i:IX,((block i).erase i).card=4 := by decide
  exact h i⟩
theorem omitted_injective : Function.Injective omitted := by
  intro i j; exact (show ∀a b:IX,omitted a=omitted b→a=b by decide) i j
theorem omitted_check (i:IX) : i∉(omitted i).1 ∧ insert i (omitted i).1=block i := by
  exact (show ∀i:IX,i∉(omitted i).1 ∧ insert i (omitted i).1=block i by decide) i

def interior (i:IX) (F:Form 5) : Form 4 := fun J↦
  if h:i∈J.1 then 0 else (insSign i J:ℝ)*F ⟨insert i J.1,by simp [J.2,h]⟩

def orientWeight (i:IX) : ℤ := if i∈aSet then -1 else 1
theorem interior_block (f:ℝ) (i:IX) (J:Sub 4) : interior i (F5 f) J=
    if J=omitted i then (insSign i (omitted i):ℝ)*(orientWeight i:ℝ)*f else 0 := by
  by_cases inJ:i∈J.1
  · have ne:J≠omitted i := by intro e; rw [e] at inJ; exact (omitted_check i).1 inJ
    simp [interior,inJ,ne]
  let I:Sub 5:=⟨insert i J.1,by simp [J.2,inJ]⟩
  have eqmem : i∈I.1 := mem_insert_self _ _
  have erase : I.1.erase i=J.1 := Finset.erase_insert inJ
  have ine : J=omitted i ↔ I.1=block i := by
    constructor
    · intro e; change insert i J.1=block i; rw [e,(omitted_check i).2]
    · intro e; apply Subtype.ext; rw [←erase,e]; rfl
  have part (i:IX) : i∈sSet ↔ i∉aSet := Finset.mem_compl
  change (if _h:i∈J.1 then 0 else _) = _; rw [dif_neg inJ]
  change (insSign i J:ℝ)*(f*(volumeGen S5 I-volumeGen A5 I))=_
  by_cases a:i∈aSet
  · have ns : I≠S5 := by intro e; rw [e] at eqmem; exact ((part i).mp eqmem) a
    have iff : I=A5 ↔ J=omitted i := by rw [ine]; simp [Subtype.ext_iff,I,block,a,A5]
    by_cases j:J=omitted i <;> simp [volumeGen,ns,iff,j,orientWeight,a] <;> ring
  · have na : I≠A5 := by intro e; rw [e] at eqmem; exact a eqmem
    have iff : I=S5 ↔ J=omitted i := by rw [ine]; simp [Subtype.ext_iff,I,block,a,S5]
    by_cases j:J=omitted i <;> simp [volumeGen,na,iff,j,orientWeight,a] <;> ring

def RRstress (f:ℝ) (i j:IX) := ((Fintype.card (Equiv.Perm (Fin 4)):ℕ):ℝ)*
  inducedInner (interior i (F5 f)) (interior j (F5 f))/96

theorem ordered_contraction (f:ℝ) (i j:IX) : RRstress f i j=
    if i=j then (orientWeight i:ℝ)*(eta i:ℝ)*f^2/4 else 0 := by
  have sign : (raising (omitted i))*(insSign i (omitted i)*orientWeight i)^2=
      orientWeight i*eta i :=
    (show ∀i:IX,(raising (omitted i))*(insSign i (omitted i)*orientWeight i)^2=
      orientWeight i*eta i by decide) i
  have prod := congrArg (fun z:ℤ↦(z:ℝ)) sign
  push_cast at prod
  have card : Fintype.card (Equiv.Perm (Fin 4))=24 := by rw [Fintype.card_perm]; decide
  simp only [RRstress,card,inducedInner,interior_block]
  by_cases e:i=j
  · subst j; simp [mul_ite,ite_mul]
    linear_combination (norm:=ring_nf) f^2/4*prod
  · have ne : omitted i≠omitted j := fun h↦e (omitted_injective h)
    simp [mul_ite,ite_mul,e,ne,ne.symm]

def frameMetric (i j:IX) : ℝ := if i=j then (eta i:ℝ) else 0
theorem signed_source (f:ℝ) (i j:IX) :
    RRstress f i j=(orientWeight i:ℝ)*f^2/4*frameMetric i j := by
  rw [ordered_contraction,frameMetric]; split_ifs <;> ring

#print axioms signed_source
end AdS5CFT4.Moduli.IIB.RR
