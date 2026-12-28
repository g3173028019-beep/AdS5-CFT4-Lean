import AdS5CFT4.SUSY.CompactMixedLowTrace
/-! Reassemble both finite-color creation packets on the actual
mixed cubic. The pure-fermion F-term contributes 2V; the mixed
F-term contributes 4V independently. No super-Ward eigenvalue
assumption. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
lemma X_square_trace{N:ℕ}:Matrix.trace (X N^2)=0:=by
 have E:Matrix.trace (X N^2)= -Matrix.trace (X N^2):=by
  simp only [pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  calc
   _=∑i:Fin N,∑j:Fin N,-(X N j i*X N i j):=
    Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>X_anti i j j i))
   _=_:=by simp only [Finset.sum_neg_distrib];rw [Finset.sum_comm]
 have H:(2:ℂ) • Matrix.trace (X N^2)=0:=by
  rw [two_smul];exact add_eq_zero_iff_eq_neg.mpr E
 exact (smul_eq_zero.mp H).resolve_left (by norm_num)
lemma Fplus_oneZ{N:ℕ}(i j a b:Fin N)(u:F N):
 Fplus i j (oneZ a b u)=oneZ a b ((X N^2) i j*u):=by
 simp only [Fplus,LinearMap.sum_apply,Module.End.mul_apply,FC_oneZ,pow_two,Matrix.mul_apply,
   Finset.sum_mul,map_sum,mul_assoc,X_read]
lemma F_creation{N:ℕ}:
 (∑i:Fin N,∑j:Fin N,Fplus i j (oneZ j i (1:F N)))=V N:=by
 simp only [Fplus_oneZ,mul_one,V]
 rw [Finset.sum_comm]
lemma F_center{N:ℕ}:
 (∑i:Fin N,Fplus i i (TrZ N))=0:=by
 simp only [TrZ,map_sum,Fplus_oneZ,mul_one]
 rw [Finset.sum_comm]
 have E(a:Fin N):(∑i:Fin N,oneZ a a ((X N^2) i i))=0:=by
  rw [←map_sum]
  change oneZ a a (Matrix.trace (X N^2))=0
  rw [X_square_trace,map_zero]
 simp [E]
lemma map_cond{N:ℕ}(L:Op N)(c:Prop)[Decidable c](w:Mix N):
 L (if c then w else 0)=if c then L w else 0:=by
 by_cases E:c
 · rw [if_pos E,if_pos E]
 · rw [if_neg E,if_neg E,map_zero]
theorem actual_fermion_part{N:ℕ}:Hfermion N (V N)=(N:ℂ) • V N:=by
 simp only [Hfermion,LinearMap.sum_apply,Module.End.mul_apply,Fminus_V,map_sub,map_smul,map_cond,
  Finset.sum_sub_distrib,←Finset.smul_sum]
 have E:(∑i:Fin N,∑j:Fin N,if i=j then Fplus i j (TrZ N) else 0)=0:=by
  simpa [Finset.sum_ite_eq',Finset.sum_ite_eq] using (F_center (N:=N))
 rw [F_creation,E,sub_zero]
lemma Bplus_noZ{N:ℕ}(i j:Fin N)(u:F N):
 Bplus i j (noZ u)=∑k:Fin N,(oneZ i k (X N k j*u)-oneZ k j (X N i k*u)):=by
 simp only [Bplus,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,FC_noZ,
  BC_noZ,FC_oneZ,X_read]
lemma B_creation{N:ℕ}:
 (∑i:Fin N,∑j:Fin N,Bplus i j (noZ (X N j i)))=(2:ℂ) • V N:=by
 simp only [Bplus_noZ,Finset.sum_sub_distrib]
 have A:(∑i:Fin N,∑j:Fin N,∑k:Fin N,oneZ i k (X N k j*X N j i))=V N:=by
  unfold V
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  simp [pow_two,Matrix.mul_apply,map_sum]
 have B:(∑i:Fin N,∑j:Fin N,∑k:Fin N,oneZ k j (X N i k*X N j i))= -(V N):=by
  unfold V
  have H(i j k:Fin N):oneZ k j (X N i k*X N j i)= -(oneZ k j (X N j i*X N i k)):=by
   rw [X_anti i k j i,map_neg]
  simp_rw [H]
  simp only [Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  have Hrow(j:Fin N):(∑i:Fin N,∑k:Fin N,oneZ k j (X N j i*X N i k))=
    ∑k:Fin N,oneZ k j ((X N^2) j k):=by
   rw [Finset.sum_comm]
   simp [pow_two,Matrix.mul_apply,map_sum]
  simp_rw [Hrow]
  rw [Finset.sum_comm]
 rw [A,B,sub_neg_eq_add,two_smul]
lemma B_center{N:ℕ}:
 (∑i:Fin N,Bplus i i (noZ (TrΨ N)))=0:=by
 simp only [Bplus_noZ,Finset.sum_sub_distrib]
 rw [show (∑i:Fin N,∑k:Fin N,oneZ k i (X N i k*TrΨ N))=
    ∑i:Fin N,∑k:Fin N,oneZ i k (X N k i*TrΨ N) from Finset.sum_comm]
 abel
theorem actual_mixed_part{N:ℕ}:Hmixed N (V N)=(4*(N:ℂ)) • V N:=by
 simp only [Hmixed,LinearMap.sum_apply,Module.End.mul_apply,Bminus_V_read,map_sub,map_smul,map_cond,
   ←Finset.smul_sum,Finset.sum_sub_distrib]
 have E:(∑i:Fin N,∑j:Fin N,if i=j then Bplus i j (noZ (TrΨ N)) else 0)=0:=by
   simpa [Finset.sum_ite_eq',Finset.sum_ite_eq] using (B_center (N:=N))
 rw [B_creation,E,sub_zero]
 module
theorem actual_mixed_cubic{N:ℕ}(hN:0<N):H N (V N)=(6:ℂ) • V N:=by
 unfold H
 simp only [LinearMap.smul_apply,LinearMap.add_apply,actual_mixed_part,actual_fermion_part,smul_smul,←add_smul]
 match_scalars <;>field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
theorem V_nonzero{N:ℕ}(hN:1<N):V N≠0:=by
 intro E
 let i:Fin N:=⟨0,by omega⟩
 let j:Fin N:=⟨1,hN⟩
 have h:i≠j:=by intro J;have A:=congrArg Fin.val J;change 0=1 at A;omega
 have A:=Fminus_V i j
 rw [E,map_zero,if_neg h,sub_zero] at A
 have B:oneZ j i (1:F N)≠0:=by
  intro D
  have J:=congrArg (fun f:Mix N=>f (e j i)) D
  simp [oneZ] at J
 exact smul_ne_zero (show (N:ℂ)≠0 by exact_mod_cast (show 0<N by omega).ne') B A.symm
#print axioms actual_fermion_part
#print axioms actual_mixed_part
#print axioms actual_mixed_cubic
#print axioms V_nonzero
end AdS5CFT4.SUSY.CompactMixed
