import AdS5CFT4.SUSY.USp8Lefschetz
/-! Homogeneous degree maps of the actual symplectic exterior
operators. Derive the true number operator Euler read from the
Clifford contraction product rule, then show both degree shifts
inside the actual exterior-power submodules. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Matrix
lemma vector_resolution(v:U8):(∑i:I8,v i • vBasis i)=v:=by
 funext j
 simp [vBasis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite]
lemma create_ann_wedge(i:I8)(v:U8)(x:E8):
 create i (annih i (wedge v x))=v i • create i x+wedge v (create i (annih i x)):=by
 change ExteriorAlgebra.ι ℂ (vBasis i)*CliffordAlgebra.contractLeft (vDual i) (ExteriorAlgebra.ι ℂ v*x)=_
 rw [CliffordAlgebra.contractLeft_ι_mul,mul_sub,mul_smul_comm,←mul_assoc]
 have E:ExteriorAlgebra.ι ℂ (vBasis i)*ExteriorAlgebra.ι ℂ v= -(ExteriorAlgebra.ι ℂ v*ExteriorAlgebra.ι ℂ (vBasis i)):=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
 rw [E,neg_mul,sub_neg_eq_add,mul_assoc]
 rfl
lemma sum_create_vector(v:U8)(x:E8):(∑i:I8,v i • create i x)=wedge v x:=by
 change (∑i:I8,v i • (ExteriorAlgebra.ι ℂ (vBasis i)*x))=ExteriorAlgebra.ι ℂ v*x
 simp_rw [←smul_mul_assoc,←map_smul,←sum_mul,←map_sum,vector_resolution]
theorem number_wedge(v:U8)(x:E8):number (wedge v x)=wedge v x+wedge v (number x):=by
 unfold number
 simp only [LinearMap.sum_apply,Module.End.mul_apply]
 simp_rw [create_ann_wedge]
 rw [sum_add_distrib,sum_create_vector,map_sum]
theorem number_multi(n:ℕ)(v:Fin n→U8):
 number (ExteriorAlgebra.ιMulti ℂ n v)=(n:ℂ) • ExteriorAlgebra.ιMulti ℂ n v:=by
 induction n with
 | zero=>simp [number,ExteriorAlgebra.ιMulti_zero_apply,annih,create,wedge,Module.End.mul_apply]
 | succ n ih=>
   rw [ExteriorAlgebra.ιMulti_succ_apply]
   change number (wedge (v 0) (ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v)))=_
   rw [number_wedge,ih,map_smul]
   change (wedge (v 0) (ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v)))+
    (n:ℂ) • wedge (v 0) (ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v))=
    ((n+1:ℕ):ℂ) • wedge (v 0) (ExteriorAlgebra.ιMulti ℂ n (Matrix.vecTail v))
   rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]
theorem number_grade(n:ℕ)(x:E8)(hx:x∈Grade n):number x=(n:ℂ) • x:=by
 have H:(Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ n (M:=U8))))=Grade n:=
  ExteriorAlgebra.ιMulti_span_fixedDegree ℂ n
 rw [←H] at hx
 induction hx using Submodule.span_induction with
 | mem x hx=>obtain ⟨v,rfl⟩:=hx;exact number_multi _ _
 | zero=>simp
 | add x y hx hy hx' hy'=>rw [map_add,hx',hy',smul_add]
 | smul c x hx hx'=>rw [map_smul,hx',smul_comm]
lemma ι_grade_one(v:U8):ExteriorAlgebra.ι ℂ v∈Grade 1:=by
 change ExteriorAlgebra.ι ℂ v∈(LinearMap.range (ExteriorAlgebra.ι ℂ :U8→ₗ[ℂ]E8))^1
 rw [pow_one]
 exact LinearMap.mem_range_self _ _
lemma multi_grade(n:ℕ)(v:Fin n→U8):ExteriorAlgebra.ιMulti ℂ n v∈Grade n:=
 ExteriorAlgebra.ιMulti_range ℂ n ⟨v,rfl⟩
lemma one_grade_zero:(1:E8)∈Grade 0:=by
 simpa [ExteriorAlgebra.ιMulti_zero_apply] using multi_grade 0 (fun i=>Fin.elim0 i)
lemma wedge_grade(n:ℕ)(v:U8)(x:E8)(hx:x∈Grade n):wedge v x∈Grade (n+1):=by
 have E:ExteriorAlgebra.ι ℂ v*x∈Grade (1+n):=SetLike.mul_mem_graded (ι_grade_one v) hx
 simpa [wedge,Nat.add_comm] using E
lemma ann_multi_grade(i:I8)(n:ℕ)(v:Fin (n+1)→U8):annih i (ExteriorAlgebra.ιMulti ℂ (n+1) v)∈Grade n:=by
 induction n with
 | zero=>
   rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply]
   change CliffordAlgebra.contractLeft (vDual i) (ExteriorAlgebra.ι ℂ (v 0)*1)∈Grade 0
   rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_one,mul_zero,sub_zero]
   exact (Grade 0).smul_mem _ one_grade_zero
 | succ n ih=>
   rw [ExteriorAlgebra.ιMulti_succ_apply]
   change CliffordAlgebra.contractLeft (vDual i)
    (ExteriorAlgebra.ι ℂ (v 0)*ExteriorAlgebra.ιMulti ℂ (n+1) (Matrix.vecTail v))∈Grade (n+1)
   rw [CliffordAlgebra.contractLeft_ι_mul]
   apply (Grade _).sub_mem
   · exact (Grade _).smul_mem _ (multi_grade _ _)
   · exact wedge_grade n (v 0) _ (ih (Matrix.vecTail v))
theorem annih_grade(i:I8)(n:ℕ)(x:E8)(hx:x∈Grade (n+1)):annih i x∈Grade n:=by
 have H:Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (n+1) (M:=U8)))=Grade (n+1):=
  ExteriorAlgebra.ιMulti_span_fixedDegree ℂ (n+1)
 rw [←H] at hx
 induction hx using Submodule.span_induction with
 | mem x hx=>obtain ⟨v,rfl⟩:=hx;exact ann_multi_grade i n v
 | zero=>simp
 | add x y hx hy hx' hy'=>rw [map_add];exact (Grade n).add_mem hx' hy'
 | smul c x hx hx'=>rw [map_smul];exact (Grade n).smul_mem c hx'
theorem lefschetz_grade(n:ℕ)(x:E8)(hx:x∈Grade n):lefschetz x∈Grade (n+2):=by
 unfold lefschetz
 simp only [LinearMap.sum_apply,pairRaise,Module.End.mul_apply]
 apply (Grade _).sum_mem;intro i _
 exact wedge_grade (n+1) (vBasis (p i)) _ (wedge_grade n (vBasis (m i)) x hx)
theorem contract_grade(n:ℕ)(x:E8)(hx:x∈Grade (n+2)):contract x∈Grade n:=by
 unfold contract
 simp only [LinearMap.sum_apply,pairLower,Module.End.mul_apply]
 apply (Grade _).sum_mem;intro i _
 exact annih_grade (m i) n _ (annih_grade (p i) (n+1) x hx)
theorem graded_comm(n:ℕ)(x:E8)(hx:x∈Grade n):
 contract (lefschetz x)-lefschetz (contract x)=(4-(n:ℂ)) • x:=by
 have H:=LinearMap.congr_fun lefschetz_comm x
 change contract (lefschetz x)-lefschetz (contract x)=(4:ℂ) • x-number x at H
 rw [H,number_grade n x hx,sub_smul]
#print axioms number_wedge
#print axioms number_grade
#print axioms annih_grade
#print axioms lefschetz_grade
#print axioms contract_grade
#print axioms graded_comm
end AdS5CFT4.SUSY.USp8
