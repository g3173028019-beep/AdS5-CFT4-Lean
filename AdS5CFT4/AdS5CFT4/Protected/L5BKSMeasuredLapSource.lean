import AdS5CFT4.Protected.L5BKSMeasuredLapLong
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
lemma l5_light_mark(hN:0<N)(p:Ix N):firstMark (1:Fin 2) p 1=S (N:=N) 1 p.2 p.1:=by
 rcases p with ⟨i,j⟩
 rw [actual_first_mark_entry,pow_one,markCenter,S_trace hN 1,mul_zero,zero_smul,sub_zero]
lemma PE_own_entry(p:Ix N):(PE (ic 2 N) p) p.1 p.2=1-(if p.1=p.2 then ic 2 N else 0):=by
 have T:trace (E p:Mat N (Poly 2 N))=(1:Mat N (Poly 2 N)) p.2 p.1:=by simpa only [Matrix.one_mul] using traceE (1:Mat N (Poly 2 N)) p
 unfold PE;rw [T]
 rcases p with ⟨i,j⟩;by_cases h:i=j
 · subst j;simp [E,Matrix.single,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
 · simp [E,Matrix.single,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,h,Ne.symm h,smul_eq_mul]
lemma l5_light_second(hN:0<N)(p:Ix N):pderiv (1,d p) (pderiv (1,p) (l5Light N))=2•(1-(if p.1=p.2 then ic 2 N else 0)):=by
 change pderiv (1,d p) (pderiv (1,p) (pureTrace N 1 (1+1)))=_
 rw [actual_pure_trace_first,map_nsmul,l5_light_mark hN]
 have E:=congrArg (fun A:Mat N (Poly 2 N)=>A p.2 p.1) (dm_S (1:Fin 2) 1 (d p))
 simp only [dm,δ,if_true,one_smul] at E
 rw [E]
 simpa only [d,eq_comm,if_true,one_smul] using congrArg (fun T:Poly 2 N=>2•T) (PE_own_entry (d p))
theorem actual_l5_light_Ylap(hN:0<N):l5YLap (l5Light N)=2*((N:Poly 2 N)^2-1):=by
 unfold l5YLap
 simp_rw [l5_light_second hN,←Finset.smul_sum]
 rw [Fintype.sum_prod_type]
 have T(i:Fin N):(∑j:Fin N,(1-(if i=j then ic 2 N else 0)))=(N:Poly 2 N)-ic 2 N:=by
   rw [sum_sub_distrib];simp [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,eq_comm]
 simp_rw [T]
 simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have C0:(N:Poly 2 N)*ic 2 N=1:=by unfold ic;rw [←map_natCast (C:ℂ→+*Poly 2 N),←map_mul,mul_comm,div_mul_cancel₀ _ H,map_one]
 have U:(N:Poly 2 N)*((N:Poly 2 N)-ic 2 N)=(N:Poly 2 N)^2-1:=by rw [mul_sub,C0,pow_two]
 rw [U];norm_num
lemma l5_source_factor(N:ℕ):length5Source N=l5Heavy N*l5Light N:=rfl
lemma l5_heavy_off(p:Ix N):pderiv (1,p) (l5Heavy N)=0:=actual_pure_trace_off 1 0 (by decide) p 3
theorem actual_l5_source_Ylap(hN:0<N):l5YLap (length5Source N)=2*((N:Poly 2 N)^2-1)*l5Heavy N:=by
 rw [l5_source_factor]
 unfold l5YLap
 have T(p:Ix N):pderiv (1,d p) (pderiv (1,p) (l5Heavy N*l5Light N))=l5Heavy N*pderiv (1,d p) (pderiv (1,p) (l5Light N)):=by
   rw [pderiv_mul,l5_heavy_off p,zero_mul,zero_add,pderiv_mul,l5_heavy_off (d p),zero_mul,zero_add]
 simp_rw [T]
 rw [←Finset.mul_sum]
 change l5Heavy N*l5YLap (l5Light N)=_
 rw [actual_l5_light_Ylap hN];ring
#print axioms actual_l5_light_Ylap
#print axioms actual_l5_source_Ylap
end AdS5CFT4.Protected.TwoLoopBPS
