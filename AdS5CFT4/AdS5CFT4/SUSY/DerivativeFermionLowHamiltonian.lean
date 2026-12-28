import AdS5CFT4.SUSY.DerivativeFermionLowTrace
import Mathlib.Tactic.FieldSimp
/-! Independent zero-derivative cubic and one-derivative double
letter partner inside the dynamic supercharge construction.
All actual color contractions are retained. For the source
proportionality of Q_± in Eq3.39, the physical dimensionless
H is fixed on this sector by the independently measured compact
H=6, explicitly matching the overall 4/N normalization of the
true adjoint pair. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DerivativeFermion
lemma join_cube{K N:ℕ}(h:0<K)(m:ℕ)(i j:Fin N):
 joinPacket K N m i j (W K N)=
 if m=2 then (3/2:ℂ) • ((N:ℂ) • X K N j i-(if i=j then Matrix.trace (X K N) else 0)) else 0:=by
 unfold joinPacket
 simp only [LinearMap.smul_apply,LinearMap.sum_apply,Module.End.mul_apply,two_weighted_cubic h]
 by_cases E:m=2
 · subst m
   have T:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
   rw [T]
   simp only [Finset.sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)}:Finset (ℕ×ℕ))),
    Finset.sum_insert (by decide : (1,1) ∉ ({(2,0)}:Finset (ℕ×ℕ))),
    Finset.sum_singleton,Prod.fst,Prod.snd]
   norm_num only [Nat.reduceEqDiff, true_and,false_and,if_true,if_false,Finset.sum_const_zero,zero_add,add_zero]
   rw [←Finset.smul_sum,Finset.sum_sub_distrib]
   have A:(∑k:Fin N,X K N j i)=(N:ℂ) • X K N j i:=by simp [Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ]
   have B:(∑k:Fin N,if j=i then X K N k k else 0)=if i=j then Matrix.trace (X K N) else 0:=by
    by_cases H:i=j
    · subst j;simp [Matrix.trace,Matrix.diag]
    · simp [H,Ne.symm H,Matrix.trace,Matrix.diag]
   rw [A,B]
   module
 · rw [if_neg E]
   have H:(∑p∈Finset.antidiagonal m,∑k:Fin N,
     if p.1=1∧p.2=1 then (3:ℂ) • (X K N j i-if j=i then X K N k k else 0) else 0)=0:=by
    apply Finset.sum_eq_zero
    intro p hp
    have T:=Finset.mem_antidiagonal.mp hp
    have F:¬(p.1=1∧p.2=1):=by omega
    simp [F]
   rw [H,smul_zero]
lemma Y_read{K N:ℕ}(h:1<K)(i j:Fin N):Y K N i j=χ (⟨1,h⟩,i,j):=ψ_read h i j
def V(K N:ℕ):Fock K N:=(N:ℂ) • Matrix.trace (Y K N*X K N)-
 Matrix.trace (Y K N)*Matrix.trace (X K N)
lemma outer_cube{K N:ℕ}(h:1<K)(p:Mode K N):
 ((((mjWeight p:ℂ)⁻¹) • C p)*joinPacket K N (p.1.val+1) p.2.1 p.2.2) (W K N)=
 if p.1=(⟨1,h⟩:Fin K) then (3:ℂ) •
   (Y K N p.2.1 p.2.2*((N:ℂ) • X K N p.2.2 p.2.1-
    (if p.2.1=p.2.2 then Matrix.trace (X K N) else 0))) else 0:=by
 simp only [Module.End.mul_apply,LinearMap.smul_apply,join_cube (show 0<K by omega)]
 by_cases E:p.1=(⟨1,h⟩:Fin K)
 · rcases p with ⟨m,i,j⟩
   change m=(⟨1,h⟩:Fin K) at E
   subst m
   let U:Fock K N:=(N:ℂ) • X K N j i-(if i=j then Matrix.trace (X K N) else 0)
   change ((↑(1/(1+1:ℝ)):ℂ)⁻¹) • (C (⟨1,h⟩,i,j)) ((3/2:ℂ) • U)=
      (3:ℂ) • (Y K N i j*U)
   rw [map_smul,smul_smul,show (C (⟨1,h⟩,i,j)) U=Y K N i j*U by rw [Y_read h];rfl]
   congr 1
   norm_num
 · have F:p.1.val+1≠2:=by
    intro H;apply E;apply Fin.ext
    change p.1.val=1
    omega
   simp [E,F]
theorem Qplus_W{K N:ℕ}(h:1<K):Qplus K N (W K N)=(3:ℂ) • V K N:=by
 unfold Qplus
 simp only [LinearMap.sum_apply,outer_cube h,Fintype.sum_prod_type]
 let T:Fin N→Fin N→Fock K N:=fun i j=>Y K N i j*((N:ℂ) • X K N j i-
   (if i=j then Matrix.trace (X K N) else 0))
 change (∑m:Fin K,∑i:Fin N,∑j:Fin N,if m=(⟨1,h⟩:Fin K) then (3:ℂ) • T i j else 0)=_
 have A(m:Fin K):(∑i:Fin N,∑j:Fin N,if m=(⟨1,h⟩:Fin K) then (3:ℂ) • T i j else 0)=
   if m=(⟨1,h⟩:Fin K) then (3:ℂ) • ∑i:Fin N,∑j:Fin N,T i j else 0:=by
  by_cases H:m=(⟨1,h⟩:Fin K) <;>simp [H,Finset.smul_sum]
 rw [show (∑m:Fin K,∑i:Fin N,∑j:Fin N,if m=(⟨1,h⟩:Fin K) then (3:ℂ) • T i j else 0)=
  ∑m:Fin K,if m=(⟨1,h⟩:Fin K) then (3:ℂ) • ∑i:Fin N,∑j:Fin N,T i j else 0 by
   exact Finset.sum_congr rfl (fun m _=>A m)]
 simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
 congr 1
 unfold T V
 simp only [mul_sub,←Finset.smul_sum,Finset.sum_sub_distrib,mul_smul_comm,mul_ite,mul_zero,
  Finset.sum_ite_eq,Finset.mem_univ,if_true,Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul]
lemma dΦ_one(K N:ℕ):dΦ K N 1=0:=by
 unfold dΦ conv
 rw [show Finset.antidiagonal 1={(0,1),(1,0)} by decide]
 simp [Φ]
lemma dΦ_two(K N:ℕ):dΦ K N 2=(1/2:ℂ) • (X K N^2):=by
 unfold dΦ conv
 rw [show Finset.antidiagonal 2={(0,2),(1,1),(2,0)} by decide]
 simp [Φ,X,pow_two]
lemma trace_Qmat{K N:ℕ}(A:Mat K N):Q K N (Matrix.trace A)=Matrix.trace (Qmat A):=by
 simp [Matrix.trace,Matrix.diag,Qmat,map_sum]
lemma Q_X_trace{K N:ℕ}(h:1<K):Q K N (Matrix.trace (X K N))=0:=by
 unfold X
 simp [Matrix.trace,Matrix.diag,map_sum,actual_Q_Φ (show 1≤K by omega),dΦ_one]
lemma X_square_trace_zero{K N:ℕ}(h:0<K):Matrix.trace (X K N^2)=0:=by
 have E:Matrix.trace (X K N^2)= -Matrix.trace (X K N^2):=by
  simp only [pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  have T(a b:Fin N):X K N a b*X K N b a= -(X K N b a*X K N a b):=X_swap h _ _ _ _
  calc
   _=∑a:Fin N,∑b:Fin N,-(X K N b a*X K N a b):=
      Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>T a b))
   _=_:=by simp only [Finset.sum_neg_distrib];rw [Finset.sum_comm]
 have A:(2:ℂ) • Matrix.trace (X K N^2)=0:=by rw [two_smul];exact add_eq_zero_iff_eq_neg.mpr E
 exact (smul_eq_zero.mp A).resolve_left (by norm_num)
theorem Q_W{K N:ℕ}(h:1<K):Q K N (W K N)=0:=by
 rw [W_expand]
 simp only [map_sum,X,Qmat_dΦ_mul_left (show 1≤K by omega),dΦ_one,Matrix.zero_apply,
  zero_mul,zero_sub,actual_Q_Φ (show 1≤K by omega),mul_zero,neg_zero,Finset.sum_const_zero]
theorem Q_V{K N:ℕ}(h:1<K):Q K N (V K N)=((N:ℂ)/2) • W K N:=by
 have E:Q K N (Matrix.trace (Y K N*X K N))=(1/2:ℂ) • W K N:=by
  rw [trace_Qmat,Y,X,Qmat_pair (show 2≤K by omega) (show 1≤K by omega),dΦ_one,dΦ_two,
   mul_zero,sub_zero,smul_mul_assoc,Matrix.trace_smul]
  unfold W X
  rw [show (3:ℕ)=2+1 by decide,pow_succ _ 2]
 have T:Q K N (Matrix.trace (Y K N)*Matrix.trace (X K N))=0:=by
  unfold Y
  simp only [Matrix.trace,Matrix.diag,Finset.sum_mul,map_sum,Qmat_dΦ_mul_left (show 2≤K by omega)]
  have Z:Q K N (∑ i:Fin N,X K N i i)=0:=Q_X_trace h
  rw [map_sum] at Z
  rw [Z]
  simp only [mul_zero,sub_zero,←Finset.sum_mul,dΦ_two,Matrix.smul_apply,←Finset.smul_sum]
  change ((1/2:ℂ) • Matrix.trace (X K N^2))*Matrix.trace (X K N)=0
  simp [X_square_trace_zero (show 0<K by omega)]
 unfold V
 rw [map_sub,map_smul,E,T,sub_zero,smul_smul]
 congr 1
 ring
def physicalH(K N:ℕ):Op K N:=(4/(N:ℂ)) • rawH K N
theorem cubic_calibration{K N:ℕ}(h:1<K)(hN:0<N):physicalH K N (W K N)=(6:ℂ) • W K N:=by
 unfold physicalH rawH
 simp only [LinearMap.smul_apply,LinearMap.add_apply,Module.End.mul_apply,Q_W h,map_zero,zero_add,
  Qplus_W h,map_smul,Q_V h,smul_smul]
 match_scalars <;>field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
theorem partner_calibration{K N:ℕ}(h:1<K)(hN:0<N):physicalH K N (V K N)=(6:ℂ) • V K N:=by
 have E:=LinearMap.congr_fun (Qplus_square K N) (W K N)
 change Qplus K N (Qplus K N (W K N))=0 at E
 rw [Qplus_W h,map_smul] at E
 have F:Qplus K N (V K N)=0:=(smul_eq_zero.mp E).resolve_left (by norm_num)
 unfold physicalH rawH
 simp only [LinearMap.smul_apply,LinearMap.add_apply,Module.End.mul_apply,F,map_zero,add_zero,
  Qplus_W h,map_smul,Q_V h,smul_smul]
 match_scalars <;>field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring
#print axioms Qplus_W
#print axioms Q_V
#print axioms cubic_calibration
#print axioms partner_calibration
end AdS5CFT4.SUSY.DerivativeFermion
