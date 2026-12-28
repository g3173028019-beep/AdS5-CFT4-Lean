import AdS5CFT4.Localization.TensorTorusScalarEquation
/-! # Original 6d scalar-sector exterior derivative components
The entries 0123 and ij uv are read from the actual alternating coordinate
tensor, and recover the independent external wave and closed one-form
equations. The internal derivatives disappear by the zero-mode ansatz. -/
open Finset Matrix Real
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus
def ext3sign(l a b c:Fin 4):ℤ:=wordSign ![l,a,b,c]
def ext3(T:X4)(a b c:Fin 4):ℝ:=
  ∑l:Fin 4,(ext3sign l a b c:ℝ)*(-1:ℝ)^l.val*T l
theorem ext3_read_sign:∀l i,ext3sign l (tripleBasis i 0) (tripleBasis i 1) (tripleBasis i 2)=
    if l=i then (-1:ℤ)^i.val else 0:=by decide
theorem ext3_read(T:X4)(i:Fin 4):
    ext3 T (tripleBasis i 0) (tripleBasis i 1) (tripleBasis i 2)=T i:=by
  unfold ext3
  simp_rw [ext3_read_sign]
  fin_cases i <;>norm_num [Fin.sum_univ_succ]
def scalarHcomponent(T v:X4):I6→I6→I6→ℝ
  | Sum.inl a,Sum.inl b,Sum.inl c=>ext3 T a b c
  | Sum.inl a,Sum.inr i,Sum.inr j=>(torusSign i j:ℝ)*v a
  | Sum.inr i,Sum.inl a,Sum.inr j=> -(torusSign i j:ℝ)*v a
  | Sum.inr i,Sum.inr j,Sum.inl a=>(torusSign i j:ℝ)*v a
  | _,_,_=>0
def scalarDH(U V:Fin 4→X4):I6→I6→I6→I6→ℝ
  | Sum.inl i,a,b,c=>scalarHcomponent (U i) (V i) a b c
  | Sum.inr _,_,_,_=>0
def scalarExterior(U V:Fin 4→X4)(a b c d:I6):ℝ:=
  scalarDH U V a b c d-scalarDH U V b a c d+scalarDH U V c a b d-scalarDH U V d a b c
theorem actual_top_dH(U V:Fin 4→X4):
    scalarExterior U V (.inl 0) (.inl 1) (.inl 2) (.inl 3)=topDerivative U:=by
  have A:=ext3_read (U 0) 0
  have B:=ext3_read (U 1) 1
  have C:=ext3_read (U 2) 2
  have D:=ext3_read (U 3) 3
  simp [tripleBasis] at A B C D
  simp [scalarExterior,scalarDH,scalarHcomponent,topDerivative,A,B,C,D]
theorem actual_mixed_dH(U V:Fin 4→X4)(i j:Fin 4):
    scalarExterior U V (.inl i) (.inl j) (.inr 0) (.inr 1)=twoDerivative V i j:=by
  simp [scalarExterior,scalarDH,scalarHcomponent,torusSign,twoDerivative]
theorem original_wave(A:ℝ)(P:0<A)(b:X4→ℝ)(p:X4)(D:ContDiffAt ℝ 2 b p):
    let U:Fin 4→X4:=fun i j↦partial4 (fun z↦scalarTriple A b z j) p i
    let V:=scalarHess b p
    (scalarExterior U V (.inl 0) (.inl 1) (.inl 2) (.inl 3)=0 ∧
      ∀i j,scalarExterior U V (.inl i) (.inl j) (.inr 0) (.inr 1)=0)↔wave b p=0:=by
  dsimp only
  simp only [actual_top_dH,actual_mixed_dH,scalar_wave_equivalence A P b p D]
#print axioms actual_top_dH
#print axioms actual_mixed_dH
#print axioms original_wave
end AdS5CFT4.Localization.TensorTorus
