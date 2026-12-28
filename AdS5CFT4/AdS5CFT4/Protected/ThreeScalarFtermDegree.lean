import AdS5CFT4.Protected.ThreeScalarFtermCanonical
/-! The actual one-loop zero representative remains in degree six:
the projection onto trace-free matrices is linear, the three by
three Gram determinant has three degree-two factors, and homogeneous
representative uniqueness is the one for the entire measured space. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.HolomorphicFterm
open AdS5CFT4.Perturbative.HolomorphicTraceless
open scoped Classical

lemma center_entry_hom{N:ℕ}[NeZero N](a:Fin 3)(i j:Fin N):
 (P (X (a,i,j)):PP N).IsHomogeneous 1:=by
 rw [proj_X]
 have T:(tr (ι:=Fin N) a).IsHomogeneous 1:=
   IsHomogeneous.sum _ _ _ (fun i _=>isHomogeneous_X ℂ (a,i,i))
 by_cases E:i=j
 · rw [if_pos E]
   exact (isHomogeneous_X ℂ _).sub (by simpa using (isHomogeneous_C (σ:=Coord (Fin 3) (Fin N)) (c (Fin N))).mul T)
 · rw [if_neg E,sub_zero]
   exact isHomogeneous_X ℂ _

lemma pair_hom{N:ℕ}[NeZero N](a b:Fin 3):
 (P ((letter (ι:=Fin N) a*letter b).trace):PP N).IsHomogeneous 2:=by
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,map_sum,map_mul,letter]
 exact IsHomogeneous.sum _ _ _ (fun i _=>IsHomogeneous.sum _ _ _
   (fun j _=>(center_entry_hom a i j).mul (center_entry_hom b j i)))

theorem centered_degree{N:ℕ}[NeZero N]:((centered N).val:PP N).IsHomogeneous 6:=by
 change (P (raw N)).IsHomogeneous 6
 rw [raw,Matrix.det_fin_three]
 simp only [Matrix.of_apply,map_sub,map_add,map_mul]
 have H(i j k l m n:Fin 3):
   ((P ((letter (ι:=Fin N) i*letter j).trace))*
    (P ((letter (ι:=Fin N) k*letter l).trace))*
    (P ((letter (ι:=Fin N) m*letter n).trace))).IsHomogeneous 6:=
   ((pair_hom i j).mul (pair_hom k l)).mul (pair_hom m n)
 exact (((((H 0 0 1 1 2 2).sub (H 0 0 1 2 2 1)).sub (H 0 1 1 0 2 2)).add
   (H 0 1 1 2 2 0)).add (H 0 2 1 0 2 1)).sub (H 0 2 1 1 2 0)

theorem harmonic_degree{N:ℕ}[NeZero N](q:Slice (Fin 3) (Fin N))
 (hq:HSU q=0)(hI:centered N-q∈FidealSU):q.val.IsHomogeneous 6:=by
 obtain ⟨r,hr,hH,hF⟩:=homogeneous_representative (centered N).val centered_degree
 have hqH:H q.val=0:=congrArg Subtype.val hq
 have I:((centered N).val-q.val:PP N)∈Fideal:=FidealSU_val _ hI
 have eq:q.val=r:=unique_representative _ _ hqH hH
  ((Ideal.Quotient.eq.mpr I).symm.trans (Ideal.Quotient.eq.mpr hF))
 rwa [eq]

#print axioms centered_degree
#print axioms harmonic_degree
end AdS5CFT4.Protected.ThreeScalarGram
