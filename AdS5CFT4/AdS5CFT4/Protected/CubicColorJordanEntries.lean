import AdS5CFT4.Protected.CubicColorJordanProjected

/-! Exact redundant matrix-unit chart with dual transposed coordinates.
These are not N²−1 hypothesized orthogonal generators: the rank-one
projector is explicitly present in both the field and all contractions. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
abbrev I(N:ℕ):=Fin N×Fin N
variable {N:ℕ}

def swap(i:I N):I N:=(i.2,i.1)
def unit(i:I N):M N:=Matrix.single i.1 i.2 (1:ℂ)
def T(i:I N):M N:=centeredMatrix (unit i)
def D(i j k:I N):ℂ:=cubic (T i) (T j) (T k)

lemma flat_unit(i:I N):flat (unit i)=Pi.single i (1:ℂ):=by
 funext j;rcases i with ⟨a,b⟩;rcases j with ⟨c,d⟩
 simp [unit,flat,Matrix.single_apply,Pi.single_apply,Prod.mk.injEq,eq_comm]

lemma centered_trace(hN:N≠0)(A:M N):trace (centeredMatrix A)=0:=by
 have H:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN
 simp only [centeredMatrix,trace_sub,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin]
 field_simp
 simp

lemma T_trace(hN:N≠0)(i:I N):trace (T i)=0:=centered_trace hN _

lemma trace_unit(i:I N):trace (unit i)=(1:M N) i.1 i.2:=by
 rcases i with ⟨i,j⟩;by_cases h:i=j
 · subst j;simp [unit]
 · simp [unit,Matrix.one_apply,h]

lemma trace_dual_center(i:I N)(A:M N):trace (A*T (swap i))=(centeredMatrix A) i.1 i.2:=by
 simp only [T,centeredMatrix,mul_sub,Matrix.mul_smul,trace_sub,trace_smul,trace_mul_single,unit,swap,mul_one,smul_eq_mul,smul_apply,
   MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
 have H:trace (Matrix.single i.2 i.1 (1:ℂ))=(1:M N) i.1 i.2:=by
  rcases i with ⟨i,j⟩;by_cases h:i=j
  · subst j;simp
  · simp [Matrix.one_apply,h,Ne.symm h]
 rw [H]
 change A i.1 i.2-(N:ℂ)⁻¹*(1:M N) i.1 i.2*trace A=A i.1 i.2-((N:ℂ)⁻¹*trace A)*(1:M N) i.1 i.2
 ring

lemma actual_projected_general(A B:M N):projected A*ᵥflat B=flat (centeredMatrix (jprod A (centeredMatrix B))):=by
 rw [projected,←mulVec_mulVec,←mulVec_mulVec,traceless_vec,actual_jordan,traceless_vec]

/-- Actual matrix entry of the compressed Jordan color insertion, matching
one cubic trace vertex with the same covariance as the original centered field. -/
lemma projected_entry(A:M N)(i j:I N):projected A i j=cubic A (T j) (T (swap i)):=by
 have H:=congrFun (actual_projected_general A (unit j)) i
 rw [flat_unit,mulVec_single_one] at H
 change projected A i j=(centeredMatrix (jprod A (T j))) i.1 i.2 at H
 rw [H,cubic,trace_dual_center]

lemma traceless_entry(hN:N≠0)(i j:I N):traceless N i j=trace (T j*T (swap i)):=by
 have H:=congrFun (traceless_vec (unit j)) i
 rw [flat_unit,mulVec_single_one] at H
 change traceless N i j=T j i.1 i.2 at H
 rw [H,trace_dual_center,centeredMatrix,T_trace hN,mul_zero,zero_smul,sub_zero]

lemma trace_traceless(hN:N≠0):trace (traceless N)=(N:ℂ)^2-1:=by
 have H:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN
 simp only [traceless,trace_sub,trace_one,Fintype.card_prod,Fintype.card_fin,center,trace_smul,trace_vecMulVec,identity_dot,smul_eq_mul,Nat.cast_mul]
 field_simp <;> ring

lemma D_swap12(i j k:I N):D i j k=D j i k:=symmetric_cubic _ _ _
lemma D_cyclic(i j k:I N):D i j k=D j k i:=cyclic_cubic _ _ _

#print axioms projected_entry
#print axioms traceless_entry
#print axioms trace_traceless
end AdS5CFT4.Protected.CubicColor
