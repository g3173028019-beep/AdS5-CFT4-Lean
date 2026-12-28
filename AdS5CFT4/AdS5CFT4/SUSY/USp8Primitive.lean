import AdS5CFT4.SUSY.USp8ExteriorDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Primitive symplectic tensors: actual homogeneous trace maps
with constructive right inverses at the three degrees used by 5d
maximal supergravity. No dimension subtraction without surjectivity. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Matrix
theorem annih_grade_zero(i:I8)(x:E8)(hx:x∈Grade 0):annih i x=0:=by
 have H:(Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ 0 (M:=U8))))=Grade 0:=
  ExteriorAlgebra.ιMulti_span_fixedDegree ℂ 0
 rw [←H] at hx
 induction hx using Submodule.span_induction with
 | mem x hx=>obtain ⟨v,rfl⟩:=hx;simp [annih,ExteriorAlgebra.ιMulti_zero_apply]
 | zero=>simp
 | add x y hx hy hx' hy'=>simp [hx',hy']
 | smul c x hx hx'=>simp [hx']
theorem contract_zero_degree(x:E8)(hx:x∈Grade 0):contract x=0:=by
 simp [contract,pairLower,LinearMap.sum_apply,Module.End.mul_apply,annih_grade_zero _ x hx]
theorem contract_one_degree(x:E8)(hx:x∈Grade 1):contract x=0:=by
 unfold contract
 simp only [LinearMap.sum_apply,pairLower,Module.End.mul_apply]
 apply sum_eq_zero;intro i _
 exact annih_grade_zero _ _ (annih_grade _ 0 x hx)
def traceMap(k:ℕ):(Grade (k+2))→ₗ[ℂ] Grade k:=
 contract.restrict (fun x hx=>contract_grade k x hx)
def primitive(k:ℕ):Submodule ℂ ((Grade (k+2))):=LinearMap.ker (traceMap k)
theorem right_zero_degree(x:E8)(hx:x∈Grade 0):
 contract ((1/4:ℂ) • lefschetz x)=x:=by
 have H:=graded_comm 0 x hx
 rw [contract_zero_degree x hx,map_zero,sub_zero] at H
 simp only [Nat.cast_zero,sub_zero] at H
 rw [map_smul,H,smul_smul]
 norm_num
theorem right_one_degree(x:E8)(hx:x∈Grade 1):
 contract ((1/3:ℂ) • lefschetz x)=x:=by
 have H:=graded_comm 1 x hx
 rw [contract_one_degree x hx,map_zero,sub_zero] at H
 norm_num at H
 rw [map_smul,H,smul_smul]
 norm_num
theorem right_two_degree(x:E8)(hx:x∈Grade 2):
 contract ((1/2:ℂ) • lefschetz x-(1/12:ℂ) • lefschetz (lefschetz (contract x)))=x:=by
 have H:=graded_comm 2 x hx
 norm_num at H
 have H1:contract (lefschetz x)=(2:ℂ) • x+lefschetz (contract x):=sub_eq_iff_eq_add.mp H
 have hy:contract x∈Grade 0:=contract_grade 0 x hx
 have H0:=graded_comm 0 (contract x) hy
 rw [contract_zero_degree _ hy,map_zero,sub_zero] at H0
 norm_num at H0
 have H2:=graded_comm 2 (lefschetz (contract x)) (lefschetz_grade 0 _ hy)
 rw [H0,map_smul] at H2
 norm_num at H2
 have H3:contract (lefschetz (lefschetz (contract x)))=(6:ℂ) • lefschetz (contract x):=by
  rw [sub_eq_iff_eq_add] at H2
  rw [H2]
  module
 rw [map_sub,map_smul,map_smul,H1,H3]
 module
theorem trace_zero_surj:Function.Surjective (traceMap 0):=by
 intro x
 refine ⟨⟨(1/4:ℂ) • lefschetz x,(Grade _).smul_mem _ (lefschetz_grade 0 x x.property)⟩,?_⟩
 apply Subtype.ext
 exact right_zero_degree x x.property
theorem trace_one_surj:Function.Surjective (traceMap 1):=by
 intro x
 refine ⟨⟨(1/3:ℂ) • lefschetz x,(Grade _).smul_mem _ (lefschetz_grade 1 x x.property)⟩,?_⟩
 apply Subtype.ext
 exact right_one_degree x x.property
theorem trace_two_surj:Function.Surjective (traceMap 2):=by
 intro x
 refine ⟨⟨(1/2:ℂ) • lefschetz x-(1/12:ℂ) • lefschetz (lefschetz (contract x)),?_⟩,?_⟩
 · apply (Grade _).sub_mem
   · exact (Grade _).smul_mem _ (lefschetz_grade 2 x x.property)
   · exact (Grade _).smul_mem _ (lefschetz_grade 2 _ (lefschetz_grade 0 _ (contract_grade 0 x x.property)))
 apply Subtype.ext
 exact right_two_degree x x.property
theorem grade_dim(n:ℕ):Module.finrank ℂ (Grade n)=Nat.choose 8 n:=by simp [Grade,U8]
theorem primitive_dim(k:ℕ)(h:Function.Surjective (traceMap k)):
 Module.finrank ℂ (primitive k)+Nat.choose 8 k=Nat.choose 8 (k+2):=by
 have H:=LinearMap.finrank_range_add_finrank_ker (traceMap k)
 rw [←grade_dim k,←grade_dim (k+2),primitive,add_comm]
 rw [LinearMap.range_eq_top.mpr h,finrank_top] at H
 exact H
theorem maximal_primitive_content:
 Module.finrank ℂ (primitive 0)=27∧Module.finrank ℂ (primitive 1)=48∧Module.finrank ℂ (primitive 2)=42:=by
 have h0:=primitive_dim 0 trace_zero_surj
 have h1:=primitive_dim 1 trace_one_surj
 have h2:=primitive_dim 2 trace_two_surj
 norm_num [Nat.choose] at h0 h1 h2
 omega
#print axioms right_two_degree
#print axioms trace_zero_surj
#print axioms trace_one_surj
#print axioms trace_two_surj
#print axioms maximal_primitive_content
end AdS5CFT4.SUSY.USp8
