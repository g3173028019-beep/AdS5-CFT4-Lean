import AdS5CFT4.SUSY.RankWallOSpBasis
/-! The actual selected real osp(4|4) matrix algebra. Matrices
have complex scalar entries but a proven entrywise real
condition, so the odd space has sixteen *real* dimensions.
The symplectic twistor and compact orthogonal equations are
computed from J instead of presumed from a group name.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.RankOSp
open IIBSpin SharedGrading

def entryReal{ι κ:Type*}(A:Matrix ι κ ℂ):Prop:=mbar A=A
lemma real_mul{ι κ μ :Type*}[Fintype κ]
 (A:Matrix ι κ ℂ)(B:Matrix κ μ ℂ)(ha:entryReal A)(hb:entryReal B):entryReal (A*B):=by
 unfold entryReal at *;rw [mbar_mul,ha,hb]
lemma real_add{ι κ:Type*}(A B:Matrix ι κ ℂ)(ha:entryReal A)(hb:entryReal B):entryReal (A+B):=by
 unfold entryReal at *
 ext i j
 have Ha:=congrArg (fun M:Matrix ι κ ℂ=>M i j) ha
 have Hb:=congrArg (fun M:Matrix ι κ ℂ=>M i j) hb
 simp [mbar,Matrix.map_apply] at Ha Hb ⊢
 rw [Ha,Hb]
lemma real_neg{ι κ:Type*}(A:Matrix ι κ ℂ)(ha:entryReal A):entryReal (-A):=by
 unfold entryReal at *;rw [mbar_neg,ha]
lemma real_sub{ι κ:Type*}(A B:Matrix ι κ ℂ)(ha:entryReal A)(hb:entryReal B):entryReal (A-B):=by
 rw [sub_eq_add_neg];exact real_add A (-B) ha (real_neg B hb)
lemma real_transpose{ι κ:Type*}(A:Matrix ι κ ℂ)(ha:entryReal A):entryReal Aᵀ:=by
 unfold entryReal at *
 ext i j
 exact congrArg (fun M:Matrix ι κ ℂ=>M j i) ha
lemma conjTranspose_of_real{ι κ:Type*}(A:Matrix ι κ ℂ)(ha:entryReal A):Aᴴ=Aᵀ:=by
 ext i j
 exact congrArg (fun M:Matrix ι κ ℂ=>M j i) ha
lemma J_real:entryReal J:=by
 unfold entryReal J
 simp only [mbar_blocks,mbar_zero,mbar_one,mbar_neg]
lemma J_skew:Jᵀ= -J:=by
 simp [J,Matrix.fromBlocks_transpose,Matrix.fromBlocks_neg]
lemma J_sq:J*J= -1:=by
 simp only [J,Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one]
 rw [←Matrix.fromBlocks_one,Matrix.fromBlocks_neg,neg_zero]

def OSPEven(A:TMat)(D:FMat):Prop:=
 entryReal A ∧ entryReal D ∧ Aᵀ*J+J*A=0 ∧ Dᵀ+D=0
def OSPTop(B C:SpinFlavor):TMat:= -((B*Cᵀ+C*Bᵀ)*J)
def OSPBottom(B C:SpinFlavor):FMat:= -(Bᵀ*J*C+Cᵀ*J*B)
def OSPRawOdd(B:SpinFlavor):SMat:=fromBlocks 0 B (-(Bᵀ*J)) 0

lemma cross_symmetric(B C:SpinFlavor):(B*Cᵀ+C*Bᵀ)ᵀ=B*Cᵀ+C*Bᵀ:=by
 simp [Matrix.transpose_add,Matrix.transpose_mul,add_comm]
theorem osp_odd_odd_real(B C:SpinFlavor)(hb:entryReal B)(hc:entryReal C):
 OSPEven (OSPTop B C) (OSPBottom B C):=by
 refine ⟨?_,?_,?_,?_⟩
 · exact real_neg _ (real_mul _ _ (real_add _ _ (real_mul _ _ hb (real_transpose _ hc))
    (real_mul _ _ hc (real_transpose _ hb))) J_real)
 · exact real_neg _ (real_add _ _ (real_mul _ _ (real_mul _ _ (real_transpose _ hb) J_real) hc)
    (real_mul _ _ (real_mul _ _ (real_transpose _ hc) J_real) hb))
 · unfold OSPTop
   rw [Matrix.transpose_neg,Matrix.transpose_mul,cross_symmetric,J_skew]
   simp [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
 · unfold OSPBottom
   simp only [Matrix.transpose_neg,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,J_skew,
      Matrix.neg_mul,Matrix.mul_neg,←Matrix.mul_assoc,neg_add,neg_neg]
   abel

theorem osp_actual_odd_odd(B C:SpinFlavor):
 superBracket true true (OSPRawOdd B) (OSPRawOdd C)=evenM (OSPTop B C) (OSPBottom B C):=by
 simp [superBracket,OSPRawOdd,evenM,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,OSPTop,OSPBottom,
   Matrix.mul_neg,Matrix.neg_mul,Matrix.add_mul,←Matrix.mul_assoc,neg_add,add_comm]

theorem osp_even_even(A L:TMat)(D E:FMat)(ha:OSPEven A D)(hl:OSPEven L E):
 OSPEven (A*L-L*A) (D*E-E*D):=by
 refine ⟨real_sub _ _ (real_mul _ _ ha.1 hl.1) (real_mul _ _ hl.1 ha.1),
   real_sub _ _ (real_mul _ _ ha.2.1 hl.2.1) (real_mul _ _ hl.2.1 ha.2.1),?_,?_⟩
 · have Ha:=eq_neg_of_add_eq_zero_left ha.2.2.1
   have Hl:=eq_neg_of_add_eq_zero_left hl.2.2.1
   simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,
      Ha,Hl,Matrix.mul_neg]
   simp only [←Matrix.mul_assoc,Ha,Hl,Matrix.neg_mul,neg_neg]
   abel
 · have Hd:=eq_neg_of_add_eq_zero_left ha.2.2.2
   have He:=eq_neg_of_add_eq_zero_left hl.2.2.2
   simp [Matrix.transpose_sub,Matrix.transpose_mul,Hd,He] <;>abel

theorem osp_even_odd_real(A:TMat)(D:FMat)(B:SpinFlavor)(ha:OSPEven A D)(hb:entryReal B):
 entryReal (A*B-B*D):=
 real_sub _ _ (real_mul _ _ ha.1 hb) (real_mul _ _ hb ha.2.1)
theorem osp_actual_even_odd(A:TMat)(D:FMat)(B:SpinFlavor)(ha:OSPEven A D):
 superBracket false true (evenM A D) (OSPRawOdd B)=OSPRawOdd (A*B-B*D):=by
 have Ha:=eq_neg_of_add_eq_zero_left ha.2.2.1
 have Hd:=eq_neg_of_add_eq_zero_left ha.2.2.2
 have E:D*(-(Bᵀ*J))- (-(Bᵀ*J))*A= -((A*B-B*D)ᵀ*J):=by
  simp only [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Hd,
    Matrix.mul_assoc,Ha,neg_sub,neg_neg]
 simp only [superBracket,OSPRawOdd,evenM,Bool.false_and,Bool.false_eq_true,ite_false,
   Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
   sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add,neg_zero,add_zero]
 rw [←sub_eq_add_neg,←sub_eq_add_neg,E]

/-- The complex matrix carrier restricted to the actual real
coefficient subspace; no real/complex dimension conflation. -/
def realOdd:Submodule ℝ SpinFlavor where
 carrier:={B|entryReal B}
 zero_mem':=mbar_zero
 add_mem':=fun ha hb=>real_add _ _ ha hb
 smul_mem':=by
  intro r B hb
  change mbar ((r:ℂ) • B)=(r:ℂ) • B
  rw [mbar_smul,show star (r:ℂ)=(r:ℂ) by simp,show mbar B=B from hb]
def realOddEquiv:realOdd≃ₗ[ℝ] Matrix T4 F4 ℝ where
 toFun B:=fun i j=>(B.val i j).re
 invFun M:=⟨fun i j=>(M i j:ℂ),by
  change entryReal (fun i j=>(M i j:ℂ):SpinFlavor)
  unfold entryReal
  ext i j
  change star (M i j:ℂ)=(M i j:ℂ)
  simp⟩
 left_inv:=by
  intro B;apply Subtype.ext
  ext i j
  have E:=congrArg (fun M:SpinFlavor=>M i j) B.property
  change star (B.val i j)=B.val i j at E
  apply Complex.ext
  · simp
  · have H:=congrArg Complex.im E
    simp [Complex.star_def] at H
    simp;linarith
 right_inv:=by intro M;ext i j;simp
 map_add':=by
  intro A B;ext i j
  change (A.val i j+B.val i j).re=(A.val i j).re+(B.val i j).re
  simp
 map_smul':=by
  intro r A;ext i j
  change ((r:ℂ)*A.val i j).re=r*(A.val i j).re
  simp [Complex.mul_re]
theorem osp_odd_dim:Module.finrank ℝ realOdd=16:=by
 rw [LinearEquiv.finrank_eq realOddEquiv]
 simp [Module.finrank_matrix,T4,S2,F4]

#print axioms osp_actual_odd_odd
#print axioms osp_odd_odd_real
#print axioms osp_actual_even_odd
#print axioms osp_even_even
#print axioms osp_odd_dim
end AdS5CFT4.SUSY.Super.RankOSp
