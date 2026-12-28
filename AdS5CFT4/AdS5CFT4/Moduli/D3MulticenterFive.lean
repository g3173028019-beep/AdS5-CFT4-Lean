import AdS5CFT4.Moduli.D3RRStress

/-! Five-form with arbitrary Cartesian D3 transverse gradient. In the
orthonormal frame the pair for direction a is vol_{0123a}−*₆eᵃ (in
the given orientation). Its ten-dimensional Hodge test is applied to
all exterior five-forms, not just its six electric components. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.RR.Multi
open Finset BigOperators
def parallelSet:Finset IX := univ.filter (fun i↦i.val<4)
def ti (a:Fin 6):IX := Fin.natAdd 4 a
def E (a:Fin 6):Sub 5 := ⟨insert (ti a) parallelSet,(show ∀a:Fin 6,(insert (ti a) parallelSet).card=5 by decide) a⟩
def M (a:Fin 6):Sub 5 := comp5 (E a)
def eps (a:Fin 6):ℤ := -(-1)^a.val
def oneFlux (a:Fin 6):Form 5 := fun J↦volumeGen (E a) J+(eps a:ℝ)*volumeGen (M a) J
def fullFlux (v:Fin 6→ℝ):Form 5 := fun J↦∑a,v a*oneFlux a J

theorem pair_split (a:Fin 6) :
    shuffle (E a).1 (M a).1*eps a=raising (E a) ∧
    shuffle (M a).1 (E a).1=raising (M a)*eps a :=
  (show ∀a:Fin 6,shuffle (E a).1 (M a).1*eps a=raising (E a) ∧
    shuffle (M a).1 (E a).1=raising (M a)*eps a by decide) a

theorem paired_selfdual (a:Fin 6) : HodgePair (oneFlux a) (oneFlux a) := by
  intro α
  have l:wedgeTop α (oneFlux a)=wedgeTop α (volumeGen (E a))+(eps a:ℝ)*wedgeTop α (volumeGen (M a)) := by
    simp only [wedgeTop,oneFlux,Finset.mul_sum,mul_add,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro I _; ring
  have r:inducedInner α (oneFlux a)=inducedInner α (volumeGen (E a))+(eps a:ℝ)*inducedInner α (volumeGen (M a)) := by
    simp only [inducedInner,oneFlux,Finset.mul_sum,mul_add,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro I _; ring
  have c:comp5 (M a)=E a := involute (E a)
  obtain ⟨hs,hm⟩:=pair_split a
  have s:=congrArg (fun z:ℤ↦(z:ℝ)) hs; have m:=congrArg (fun z:ℤ↦(z:ℝ)) hm; push_cast at s m
  rw [l,r,wedge_vol,wedge_vol,inner_vol,inner_vol,c,show comp5 (E a)=M a from rfl]
  linear_combination (norm:=ring_nf) α (M a)*m+α (E a)*s

theorem multicenter_selfdual (v:Fin 6→ℝ) : HodgePair (fullFlux v) (fullFlux v) := by
  intro α
  have l:wedgeTop α (fullFlux v)=∑a,v a*wedgeTop α (oneFlux a) := by
    simp only [wedgeTop,fullFlux,Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro I _; ring
  have r:inducedInner α (fullFlux v)=∑a,v a*inducedInner α (oneFlux a) := by
    simp only [inducedInner,fullFlux,Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro I _; ring
  rw [l,r]; simp only [paired_selfdual _ α]

/-- Int coefficients of the raw metric contraction of two wedge
generators. A single nonzero summand remains precisely if the deleted
four-indices sets agree. -/
def deleted (i:IX) (I:Sub 5) (h:i∈I.1):Sub 4 :=
  ⟨I.1.erase i,by rw [Finset.card_erase_of_mem h,I.2]⟩
def sparse (i j:IX) (I K:Sub 5):ℤ :=
  if hi:i∈I.1 then if hj:j∈K.1 then if deleted i I hi=deleted j K hj then
    raising (deleted i I hi)*insSign i (deleted i I hi)*insSign j (deleted j K hj)
    else 0 else 0 else 0

theorem interior_gen (i:IX) (I:Sub 5) (J:Sub 4) :
    interior i (volumeGen I) J=if h:i∈I.1 then (insSign i (deleted i I h):ℝ)*volumeGen (deleted i I h) J else 0 := by
  by_cases h:i∈J.1
  · rw [interior,dif_pos h]; split
    · rename_i t; have ne:J≠deleted i I t := by intro e; rw [e] at h; exact notMem_erase _ _ h
      simp [volumeGen,ne]
    · rfl
  rw [interior,dif_neg h]; split
  · rename_i t
    have iff : (⟨insert i J.1,by simp [J.2,h]⟩:Sub 5)=I ↔ J=deleted i I t := by
      constructor
      · intro e; apply Subtype.ext; change J.1=I.1.erase i; rw [←e]; simp [h]
      · intro e; apply Subtype.ext; simp [e,deleted,insert_erase t]
    by_cases e:J=deleted i I t
    · have ie:=iff.mpr e; simp only [volumeGen,if_pos ie,if_pos e,mul_one]; rw [e]
    · have ie:=fun h↦e (iff.mp h); simp only [volumeGen,if_neg ie,if_neg e,mul_zero]
  · rename_i ne
    have notEq : (⟨insert i J.1,by simp [J.2,h]⟩:Sub 5)≠I := by
      intro e; apply ne; rw [←e]; simp
    simp [volumeGen,notEq]

theorem sparse_contract (i j:IX) (I K:Sub 5) :
    inducedInner (interior i (volumeGen I)) (interior j (volumeGen K))=(sparse i j I K:ℝ) := by
  unfold inducedInner sparse
  by_cases hi:i∈I.1 <;> by_cases hj:j∈K.1 <;> simp [interior_gen,hi,hj,volumeGen,mul_ite,ite_mul]
  by_cases e:deleted i I hi=deleted j K hj
  · simp [e,mul_assoc]
  · simp [e,Ne.symm e]

#print axioms multicenter_selfdual
#print axioms sparse_contract
end AdS5CFT4.Moduli.IIB.RR.Multi
