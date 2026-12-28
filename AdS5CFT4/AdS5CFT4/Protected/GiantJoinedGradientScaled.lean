import AdS5CFT4.Protected.GiantAdjugateMatrixDerivative
/-! Actual mixed Hessian of the determinant-marked two-X word,
multiplied by the determinant in the original polynomial domain. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative
open scoped Classical
def openJoined(N:ℕ):GM N:=adj N*Xmat N*Zmat N+Zmat N*Xmat N*adj N

theorem scaled_actual_joined_gradient{N:ℕ}(a b:Fin N):
 giant N•mpart true a b (grad false (joined N))=
 (adj N a b)•openJoined N-adj N*inserted a b*(adj N*Xmat N*Zmat N)-
  (Zmat N*Xmat N*adj N)*inserted a b*adj N+
  giant N•((adj N*Xmat N)*inserted a b+inserted a b*(Xmat N*adj N)):=by
 rw [actual_joined_gradient_X,mpart_add_giant]
 simp only [mpart_mul,mpart_X_true,mpart_adj_identity_Z,zero_mul,mul_zero,zero_add,add_zero]
 have L:giant N•(mpart true a b (adj N)*Xmat N*Zmat N)=
     (giant N•mpart true a b (adj N))*Xmat N*Zmat N:=by
   simp only [Matrix.smul_mul]
 have R:giant N•(Zmat N*Xmat N*mpart true a b (adj N))=
     Zmat N*Xmat N*(giant N•mpart true a b (adj N)):=by
   simp only [Matrix.mul_smul]
 rw [smul_add,smul_add,smul_add,L,R,adj_scaled_derivative]
 unfold openJoined
 simp only [sub_mul,mul_sub,smul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
 abel

lemma inserted_entry{N:ℕ}(U V:GM N)(a b i j:Fin N):
 (U*inserted a b*V) i j=U i b*V a j:=by
 simpa only [inserted] using sandwich_entry U V i j a b

theorem scaled_joined_entry{N:ℕ}(a b i j:Fin N):
 giant N*part true a b (grad false (joined N) i j)=
 adj N a b*openJoined N i j-adj N i b*(adj N*Xmat N*Zmat N) a j-
 (Zmat N*Xmat N*adj N) i b*adj N a j+
 giant N*((adj N*Xmat N) i b*(1:GM N) a j+(1:GM N) i b*(Xmat N*adj N) a j):=by
 have H:=congrArg (fun M:GM N=>M i j) (scaled_actual_joined_gradient a b)
 simp only [Matrix.smul_apply,smul_eq_mul,mpart,Matrix.sub_apply,Matrix.add_apply,inserted_entry] at H
 have L:((adj N*Xmat N)*inserted a b) i j=(adj N*Xmat N) i b*(1:GM N) a j:=by
   simpa only [mul_one] using inserted_entry (adj N*Xmat N) 1 a b i j
 have R:(inserted a b*(Xmat N*adj N)) i j=(1:GM N) i b*(Xmat N*adj N) a j:=by
   simpa only [one_mul] using inserted_entry 1 (Xmat N*adj N) a b i j
 rw [L,R] at H
 exact H

#print axioms scaled_actual_joined_gradient
#print axioms scaled_joined_entry
end AdS5CFT4.Protected.GiantLoop
