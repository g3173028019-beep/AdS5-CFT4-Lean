import AdS5CFT4.Moduli.TenS5ChiralE6Boost
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset Matrix Real ChiralTTGeometry
open scoped Matrix BigOperators
theorem actual_inside_trace(d:Vec)(tp:∀i,0<d i)(g:Pair15)(hm:mixed g=false)(χ:ℝ):
 (K d g*boost (-χ)*(K d g)ᵀ*boost χ).trace=(K d g*(K d g)ᵀ).trace:=by
 have C:=actual_inside_Ktcomm d tp g hm
 have PC:P*(K d g)ᵀ=(K d g)ᵀ*P:=by
   rw [←actual_Xsquare]
   calc _=X*(X*(K d g)ᵀ):=by simp only [Matrix.mul_assoc]
        _=X*((K d g)ᵀ*X):=by rw [C]
        _=(X*(K d g)ᵀ)*X:=by simp only [Matrix.mul_assoc]
        _=((K d g)ᵀ*X)*X:=by rw [C]
        _=_:=by simp only [Matrix.mul_assoc]
 have BC:boost (-χ)*(K d g)ᵀ=(K d g)ᵀ*boost (-χ):=by
   unfold boost mixMatrix;simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,C,PC]
 have H:K d g*boost (-χ)*(K d g)ᵀ*boost χ=K d g*(K d g)ᵀ:=by
   calc _=K d g*(boost (-χ)*(K d g)ᵀ)*boost χ:=by simp only [Matrix.mul_assoc]
        _=K d g*((K d g)ᵀ*boost (-χ))*boost χ:=by rw [BC]
        _=K d g*(K d g)ᵀ*(boost (-χ)*boost χ):=by simp only [Matrix.mul_assoc]
        _=_:=by rw [actual_boost_inv_rev,mul_one]
 rw [H]
/-- Actual mixed pair contraction at every χ. Sparse gauge sandwich:
if a nonzero transition connects i, f(i), exactly one has X support.
Thus offdiagonal trace contributions vanish and diagonals give cosh. -/
theorem actual_mixed_trace(d:Vec)(g:Pair15)(hm:mixed g=true)(χ:ℝ):
 (K d g*boost (-χ)*(K d g)ᵀ*boost χ).trace=cosh χ*(K d g*(K d g)ᵀ).trace:=by
 change (∑i:Idx,∑j:Idx,(mono (jPartner g) (kWeight d g)*boost (-χ)*(mono (jPartner g) (kWeight d g))ᵀ) i j*boost χ j i)=_
 simp_rw [actual_mono_sandwich (jPartner g) (kWeight d g) (cert_j_invol g)]
 have E(i j:Idx):kWeight d g (jPartner g i)*boost (-χ) (jPartner g i) (jPartner g j)*kWeight d g (jPartner g j)*boost χ j i=(if i=j then (kWeight d g (jPartner g i))^2*cosh χ else 0):=by
   by_cases h:i=j
   · subst j;simp only [actual_boost_diag,cosh_neg,if_pos rfl]
     by_cases hw:kWeight d g (jPartner g i)=0
     · simp [hw]
     · have H:=actual_mixed_support d g (jPartner g i) hm hw
       rw [cert_j_invol g i] at H
       by_cases hx:xSign (jPartner g i)=0
       · have Z:=actual_support_zero (jPartner g i) hx
         rw [Z] at H;have T:supportReal i=1:=by linarith
         rw [Z,T];simp only [if_true];ring
       · have Z:=actual_support_one (jPartner g i) hx
         rw [Z] at H;have T:supportReal i=0:=by linarith
         rw [Z,T];simp only [if_true];ring
   · have hf:jPartner g i≠jPartner g j:=by intro J;apply h;have H:=congrArg (jPartner g) J;simpa [cert_j_invol] using H
     rw [actual_boost_off (-χ) (jPartner g i) (jPartner g j) hf,actual_boost_off χ j i (Ne.symm h),if_neg h]
     by_cases hw:kWeight d g (jPartner g i)=0
     · simp [hw]
     · by_cases hx:xSign i=0
       · rw [actual_Xcol_zero j i hx];ring
       · have H:=actual_mixed_support d g (jPartner g i) hm hw
         rw [cert_j_invol g i,actual_support_one i hx] at H
         have Z:supportReal (jPartner g i)=0:=by linarith
         rw [actual_Xrow_zero (jPartner g i) (jPartner g j) (actual_support_zero_imp _ Z)];ring
 simp_rw [E]
 let e:Idx≃Idx:={toFun:=jPartner g,invFun:=jPartner g,left_inv:=cert_j_invol g,right_inv:=cert_j_invol g}
 have H:(∑i:Idx,(kWeight d g (jPartner g i))^2)=∑i:Idx,(kWeight d g i)^2:=Equiv.sum_comp e (fun i=>(kWeight d g i)^2)
 calc _=∑i:Idx,(kWeight d g (jPartner g i))^2*cosh χ:=by simp
      _=cosh χ*(∑i:Idx,(kWeight d g i)^2):=by rw [←sum_mul,H];ring
      _=_:=by unfold K;rw [actual_mono_frob]
/-- Original BHS Eq4.20 second contraction, after explicit
D^{-1} conjugation. No replacement by a guessed scalar potential. -/
theorem actual_trace_conjugate(d:Vec)(g:Pair15)(χ:ℝ):(ordinaryJ g*upper d χ*(ordinaryJ g)ᵀ*lower d χ).trace=(K d g*boost (-χ)*(K d g)ᵀ*boost χ).trace:=by
 have H:(K d g)ᵀ=Dmat d*(ordinaryJ g)ᵀ*Dinv d:=by
   rw [←actual_K_read d g];simp only [Matrix.transpose_mul,(actual_Dtranspose d).1,(actual_Dtranspose d).2,Matrix.mul_assoc]
 calc _=((ordinaryJ g*Dmat d*boost (-χ)*Dmat d*(ordinaryJ g)ᵀ*Dinv d*boost χ)*Dinv d).trace:=by unfold upper lower;simp only [Matrix.mul_assoc]
      _=(Dinv d*(ordinaryJ g*Dmat d*boost (-χ)*Dmat d*(ordinaryJ g)ᵀ*Dinv d*boost χ)).trace:=Matrix.trace_mul_comm _ _
      _=((Dinv d*ordinaryJ g*Dmat d)*boost (-χ)*(Dmat d*(ordinaryJ g)ᵀ*Dinv d)*boost χ).trace:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [actual_K_read,←H]
#print axioms actual_inside_trace
#print axioms actual_mixed_trace
#print axioms actual_trace_conjugate
end AdS5CFT4.Moduli.ChiralE6
