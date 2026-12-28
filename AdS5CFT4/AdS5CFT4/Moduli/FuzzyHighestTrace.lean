import AdS5CFT4.Localization.N1StarFuzzyAlgebra
/-! N=1* fuzzy sphere, selected highest harmonic matrix norm.
Actual spin-(k−1)/2 finite generators from RankJumpNahm;
hep-th/0505107 and hep-th/0601098 deconstruction background. -/
noncomputable section
namespace AdS5CFT4.Moduli.FuzzyHighestTrace
open Matrix AdS5CFT4.Localization.RankJumpNahm
open AdS5CFT4.Localization.N1StarFuzzyAlgebra

def U(k l:ℕ):M k:=F k^l*E k^l
def M0(k l:ℕ):ℂ:=(U k l).trace
def M1(k l:ℕ):ℂ:=(U k l*Z k).trace
def M2(k l:ℕ):ℂ:=((U k l*Z k)*Z k).trace
def cas(k:ℕ):ℂ:=((k:ℂ)^2-1)/4
lemma comm_product {k:ℕ}(a b c:M k):AdS5CFT4.Localization.RankJumpNahm.comm a (b*c)=AdS5CFT4.Localization.RankJumpNahm.comm a b*c+b*AdS5CFT4.Localization.RankJumpNahm.comm a c:=by unfold AdS5CFT4.Localization.RankJumpNahm.comm;noncomm_ring
lemma trace_comm {k:ℕ}(a b:M k):(AdS5CFT4.Localization.RankJumpNahm.comm a b).trace=0:=by rw [AdS5CFT4.Localization.RankJumpNahm.comm,trace_sub,trace_mul_comm a b,sub_self]
lemma ZmoveF(k:ℕ):Z k*F k=F k*Z k-F k:=by
 have h:=ZF (k:=k);unfold AdS5CFT4.Localization.RankJumpNahm.comm at h
 calc _=(Z k*F k-F k*Z k)+F k*Z k:=by abel
      _=_:=by rw [h];abel
lemma ZmoveE(k l:ℕ):Z k*E k^l=E k^l*Z k+(l:ℂ) • E k^l:=by
 have h:AdS5CFT4.Localization.RankJumpNahm.comm (Z k) (E k^l)=(l:ℂ) • E k^l:=highest_weight l
 unfold AdS5CFT4.Localization.RankJumpNahm.comm at h
 calc _=(Z k*E k^l-E k^l*Z k)+E k^l*Z k:=by abel
      _=_:=by rw [h];abel
lemma lower_pow(k l:ℕ):
 AdS5CFT4.Localization.RankJumpNahm.comm (E k) (F k^(l+1))=(2*((l:ℂ)+1)) • (F k^l*Z k)-((l:ℂ)*((l:ℂ)+1)) • F k^l:=by
 induction l with
 | zero=>simpa using (EF (k:=k))
 | succ l ih=>
   have w:(F k^l*Z k)*F k=F k^(l+1)*Z k-F k^(l+1):=by
     rw [mul_assoc,ZmoveF,mul_sub,←mul_assoc,←pow_succ]
   rw [show F k^(l+1+1)=F k^(l+1)*F k from pow_succ _ _,comm_product,ih,EF]
   simp only [sub_mul,Matrix.smul_mul,Matrix.mul_smul,w,←pow_succ,Nat.cast_succ,smul_sub]
   module
lemma sandwichZ(k l:ℕ):(F k^l*Z k)*E k^l=U k l*Z k+(l:ℂ) • U k l:=by
 rw [mul_assoc,ZmoveE,mul_add,←mul_assoc,Matrix.mul_smul];rfl
lemma sandwichZ2(k l:ℕ):(F k^l*(Z k*Z k))*E k^l=(U k l*Z k)*Z k+(2*(l:ℂ)) • (U k l*Z k)+(l:ℂ)^2 • U k l:=by
 calc
  _=(F k^l*Z k)*(Z k*E k^l):=by noncomm_ring
  _=((F k^l*Z k)*E k^l)*Z k+(l:ℂ) • ((F k^l*Z k)*E k^l):=by rw [ZmoveE,mul_add,Matrix.mul_smul,←mul_assoc]
  _=_:=by rw [sandwichZ];simp only [add_mul,Matrix.smul_mul,smul_add,smul_smul];module
lemma comm_through(k l:ℕ):
 AdS5CFT4.Localization.RankJumpNahm.comm (E k) (F k^(l+1)*E k^l)=(2*((l:ℂ)+1)) • (U k l*Z k)+((l:ℂ)*((l:ℂ)+1)) • U k l:=by
 have h:AdS5CFT4.Localization.RankJumpNahm.comm (E k) (E k^l)=0:=highest_up l
 rw [comm_product,lower_pow,h,mul_zero,add_zero,sub_mul,Matrix.smul_mul,Matrix.smul_mul,sandwichZ]
 change _-((l:ℂ)*((l:ℂ)+1)) • U k l=_
 simp only [smul_add,smul_smul]
 module
lemma FE_formula(k:ℕ):F k*E k=cas k • (1:M k)-Z k*Z k-Z k:=by
 have h:=EF (k:=k);unfold AdS5CFT4.Localization.RankJumpNahm.comm at h
 have e:E k*F k=F k*E k+(2:ℂ) • Z k:=by
   calc _=(E k*F k-F k*E k)+F k*E k:=by abel
        _=_:=by rw [h];abel
 have a:=casimir (k:=k);rw [transverse] at a
 change (1/2:ℂ) • (E k*F k+F k*E k)+Z k*Z k=cas k • (1:M k) at a
 calc
  _=(1/2:ℂ) • (E k*F k+F k*E k)-Z k:=by rw [e];module
  _=_:=by rw [eq_sub_of_add_eq a]
lemma actual_U_succ(k l:ℕ):U k (l+1)=F k^l*(F k*E k)*E k^l:=by
 simp only [U,pow_succ (F k) l,pow_succ' (E k) l];noncomm_ring
lemma matrix_insert(k l:ℕ):
 U k (l+1)=(cas k-(l:ℂ)*((l:ℂ)+1)) • U k l-(2*(l:ℂ)+1) • (U k l*Z k)-(U k l*Z k)*Z k:=by
 rw [actual_U_succ,FE_formula]
 simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,sandwichZ,sandwichZ2]
 change cas k • U k l-(_+_+_)-(_+_) = _
 module

theorem first_trace(k l:ℕ):2*M1 k l+(l:ℂ)*M0 k l=0:=by
 have H:=congrArg Matrix.trace (comm_through k l)
 simp only [trace_comm,trace_add,trace_smul,smul_eq_mul] at H
 change 0=2*((l:ℂ)+1)*M1 k l+(l:ℂ)*((l:ℂ)+1)*M0 k l at H
 have e:((l:ℂ)+1)*(2*M1 k l+(l:ℂ)*M0 k l)=0:=by linear_combination -H
 have ne:((l:ℂ)+1)≠0:=by exact_mod_cast (Nat.succ_ne_zero l)
 exact (mul_eq_zero.mp e).resolve_left ne
lemma reverseZE(k:ℕ):AdS5CFT4.Localization.RankJumpNahm.comm (E k) (Z k)= -E k:=by
 have h:=ZE (k:=k);unfold AdS5CFT4.Localization.RankJumpNahm.comm at h ⊢
 rw [show E k*Z k-Z k*E k= -(Z k*E k-E k*Z k) by abel,h]
lemma second_matrix(k l:ℕ):
 AdS5CFT4.Localization.RankJumpNahm.comm (E k) ((F k^(l+1)*E k^l)*Z k)=
 (2*((l:ℂ)+1)) • ((U k l*Z k)*Z k)+((l:ℂ)*((l:ℂ)+1)) • (U k l*Z k)-U k (l+1):=by
 rw [comm_product,comm_through,reverseZE]
 simp only [add_mul,Matrix.smul_mul,mul_neg,mul_assoc (F k^(l+1)) (E k^l) (E k),←pow_succ]
 rfl
theorem second_trace(k l:ℕ):M0 k (l+1)=2*((l:ℂ)+1)*M2 k l+(l:ℂ)*((l:ℂ)+1)*M1 k l:=by
 have H:=congrArg Matrix.trace (second_matrix k l)
 simp only [trace_comm,trace_sub,trace_add,trace_smul,smul_eq_mul] at H
 change 0=2*((l:ℂ)+1)*M2 k l+(l:ℂ)*((l:ℂ)+1)*M1 k l-M0 k (l+1) at H
 linear_combination H
theorem true_norm_recurrence(k l:ℕ):
 2*(2*(l:ℂ)+3)*M0 k (l+1)=((l:ℂ)+1)*((k:ℂ)^2-((l:ℂ)+1)^2)*M0 k l:=by
 have h1:=first_trace k l;have h2:=second_trace k l
 have h3:=congrArg Matrix.trace (matrix_insert k l)
 simp only [trace_sub,trace_smul,smul_eq_mul] at h3
 change M0 k (l+1)=(cas k-(l:ℂ)*((l:ℂ)+1))*M0 k l-(2*(l:ℂ)+1)*M1 k l-M2 k l at h3
 unfold cas at h3
 linear_combination 2*h2+4*((l:ℂ)+1)*h3-((l:ℂ)+1)*(3*(l:ℂ)+2)*h1

theorem actual_norm(k l:ℕ):((E k^l)ᴴ*E k^l).trace=M0 k l:=by rw [conjTranspose_pow,adj,M0,U]
theorem actual_base(k:ℕ):M0 k 0=k:=by simp [M0,U,trace_one]
/-- The actual extremal three-harmonic colour contraction. -/
theorem actual_cubic(k l m:ℕ):((E k^(l+m))ᴴ*(E k^l*E k^m)).trace=M0 k (l+m):=by rw [←pow_add,actual_norm]
#print axioms true_norm_recurrence
#print axioms actual_norm
#print axioms actual_cubic
end AdS5CFT4.Moduli.FuzzyHighestTrace
