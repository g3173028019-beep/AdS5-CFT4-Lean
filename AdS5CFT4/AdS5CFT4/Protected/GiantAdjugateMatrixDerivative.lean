import AdS5CFT4.Protected.GiantDeterminantMeanEnergy
/-! Original finite-color derivative of the adjugate, derived by
differentiating Z adjZ=(det Z)I as a polynomial identity.
Multiplication by detZ avoids assuming invertibility; cancellation
below is in the polynomial domain, not at fixed singular matrices. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative
open scoped Classical
abbrev GM(N:ℕ):=Matrix (Fin N) (Fin N) (P N)
def inserted{N:ℕ}(i j:Fin N):GM N:=Matrix.single j i 1

lemma giant_nonzero(N:ℕ):giant N≠0:=by
 intro H
 have E:=congrArg (eval (identityValues N)) H
 rw [giant,RingHom.map_det,identity_Z,Matrix.det_one,map_zero] at E
 exact one_ne_zero E

lemma mpart_diag_scalar{N:ℕ}(f:Bool)(i j:Fin N)(d:P N):
 mpart f i j (d•(1:GM N))=part f i j d•(1:GM N):=by
 apply Matrix.ext
 intro a b
 by_cases H:a=b <;>simp [mpart,part,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,H]

lemma mpart_adj_identity_Z{N:ℕ}(i j:Fin N):
 mpart true i j (Zmat N)=inserted i j:=mpart_own true i j
lemma mpart_adj_identity_X{N:ℕ}(i j:Fin N):
 mpart false i j (Xmat N)=inserted i j:=mpart_own false i j
lemma mpart_Z_false{N:ℕ}(i j:Fin N):mpart false i j (Zmat N)=0:=mpart_other false true (by decide) _ _
lemma mpart_X_true{N:ℕ}(i j:Fin N):mpart true i j (Xmat N)=0:=mpart_other true false (by decide) _ _

theorem adj_scaled_derivative{N:ℕ}(i j:Fin N):
 giant N•mpart true i j (adj N)=(adj N i j)•adj N-adj N*inserted i j*adj N:=by
 have H:Zmat N*adj N=giant N•(1:GM N):=Matrix.mul_adjugate _
 have K:adj N*Zmat N=giant N•(1:GM N):=Matrix.adjugate_mul _
 have E:=congrArg (mpart true i j) H
 have D:part true i j (giant N)=adj N i j:=
   congrArg (fun M:GM N=>M i j) (true_gradient N)
 rw [mpart_mul,mpart_adj_identity_Z,mpart_diag_scalar,D] at E
 have T:=congrArg (fun M:GM N=>adj N*M) E
 rw [mul_add,←Matrix.mul_assoc (adj N) (inserted i j) (adj N),
     ←Matrix.mul_assoc (adj N) (Zmat N) (mpart true i j (adj N)),K] at T
 simp only [Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul] at T
 exact (eq_sub_iff_add_eq.mpr (by rwa [add_comm]))

theorem adj_false_derivative{N:ℕ}(i j:Fin N):mpart false i j (adj N)=0:=by
 have H:Zmat N*adj N=giant N•(1:GM N):=Matrix.mul_adjugate _
 have K:adj N*Zmat N=giant N•(1:GM N):=Matrix.adjugate_mul _
 have E:=congrArg (mpart false i j) H
 rw [mpart_mul,mpart_Z_false,mpart_diag_scalar,false_part,zero_smul,zero_mul,zero_add] at E
 have T:=congrArg (fun M:GM N=>adj N*M) E
 rw [←Matrix.mul_assoc,K,Matrix.smul_mul,one_mul,mul_zero] at T
 apply Matrix.ext
 intro a b
 have Q:=congrArg (fun M:GM N=>M a b) T
 simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at Q
 exact (mul_eq_zero.mp Q).resolve_left (giant_nonzero N)

lemma mpart_add_giant{N:ℕ}(f:Bool)(i j:Fin N)(U V:GM N):
 mpart f i j (U+V)=mpart f i j U+mpart f i j V:=by apply Matrix.ext;intro a b;simp [mpart,part_add']

theorem actual_joined_gradient_X(N:ℕ):
 grad false (joined N)=adj N*Xmat N*Zmat N+Zmat N*Xmat N*adj N:=by
 apply Matrix.ext
 intro i j
 change part false i j (joined N)=_
 unfold joined
 change part false i j (Zmat N*Xmat N*adj N*Xmat N).trace=_
 rw [part_trace]
 simp only [mpart_mul,mpart_Z_false,adj_false_derivative,mpart_adj_identity_X,
   zero_mul,mul_zero,zero_add,add_zero,add_mul,Matrix.trace_add,Matrix.add_apply]
 have T1:((Zmat N*inserted i j)*adj N*Xmat N).trace=(adj N*Xmat N*Zmat N) i j:=by
   simpa only [inserted,Matrix.mul_assoc] using trace_sandwich (Zmat N) (adj N*Xmat N) i j
 have T2:(Zmat N*Xmat N*adj N*inserted i j).trace=(Zmat N*Xmat N*adj N) i j:=by
   simpa only [inserted,mul_one,one_mul] using
     trace_sandwich (Zmat N*Xmat N*adj N) (1:GM N) i j
 rw [T1,T2]

#print axioms adj_scaled_derivative
#print axioms adj_false_derivative
#print axioms actual_joined_gradient_X
end AdS5CFT4.Protected.GiantLoop
