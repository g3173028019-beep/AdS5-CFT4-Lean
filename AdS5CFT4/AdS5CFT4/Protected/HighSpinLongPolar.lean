import AdS5CFT4.Protected.HighSpinTraceQuotient

/-! Genuine four-variable polynomial Thomas numerator for the
separated spin-s conformal two-point tensor. No replacement by
a rank-one longitudinal tensor: the second descendant needs the
nonzero trace correction in bH^{s−1}. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Long
open AdS5CFT4.Protected.HighSpin.Polar MvPolynomial Finset
open scoped BigOperators Classical
abbrev Vec:=Fin 4→ℂ
def dot(v w:Vec):ℂ:=∑i:Fin 4,v i*w i
def lin(v:Vec):P:=∑i:Fin 4,C (v i)*X i
lemma pp_lin(v:Vec)(i:Fin 4):pderiv i (lin v)=C (v i):=by
  unfold lin;rw [map_sum,sum_eq_single i]
  · simp [pderiv_C_mul]
  · intro j hj H;simp [pderiv_C_mul,pderiv_X,H]
  · simp
lemma eval_lin(v z:Vec):eval z (lin v)=dot v z:=by simp [lin,dot]
lemma lap_lin(v:Vec):lap (lin v)=0:=by simp [lap_read,pp_lin]
lemma lin_hom(v:Vec):(lin v).IsHomogeneous 1:=by
  unfold lin
  apply IsHomogeneous.sum;intro i hi
  exact (isHomogeneous_X ℂ i).C_mul _
lemma pp_lin_pow(v:Vec)(i:Fin 4)(k:ℕ):pderiv i (lin v^k)=(k:ℂ) • (C (v i)*lin v^(k-1)):=by
  rw [pderiv_pow,pp_lin]
  simp [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_natCast] <;>ring
lemma lap_lin_pow(v:Vec)(k:ℕ)(hv:dot v v=0):lap (lin v^k)=0:=by
  rw [lap_read]
  have E(i:Fin 4):pderiv i (pderiv i (lin v^k))=((k:ℂ)*((k-1:ℕ):ℂ)) • (C (v i)*(C (v i)*lin v^(k-1-1))):=by
    rw [pp_lin_pow,Derivation.map_smul,pderiv_C_mul,pp_lin_pow,mul_smul_comm,smul_smul]
  simp_rw [E,←smul_sum]
  have H:(∑i:Fin 4,C (v i)*(C (v i)*lin v^(k-1-1)))=0:=by
    simp_rw [←mul_assoc,←map_mul,←sum_mul,←map_sum]
    rw [show (∑i:Fin 4,v i*v i)=dot v v from rfl,hv,map_zero,zero_mul]
  rw [H,smul_zero]
lemma lap_lin_times(v x:Vec)(k:ℕ)(hv:dot v v=0):
    lap (lin x*lin v^(k+1))=(2*(k+1:ℂ)) • (C (dot x v)*lin v^k):=by
  rw [lap_mul,lap_lin,lap_lin_pow v _ hv,zero_mul,mul_zero,zero_add,zero_add]
  simp_rw [pp_lin,pp_lin_pow,Nat.succ_sub_one,mul_smul_comm,←smul_sum,←mul_assoc,←map_mul,←sum_mul,←map_sum]
  rw [show (∑i:Fin 4,x i*v i)=dot x v from rfl]
  simp [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_ofNat,Nat.cast_succ] <;>ring
/-- Actual Thomas derivative d=4 on homogeneous degree s. -/
def thomas(s:ℕ)(a:Fin 4)(p:P):P:=(s:ℂ) • pderiv a p-(1/2:ℂ) • (X a*lap p)
theorem first_polar(v:Vec)(k:ℕ)(a:Fin 4)(hv:dot v v=0):
    thomas (k+1) a (lin v^(k+1))=((k+1:ℂ)^2) • (C (v a)*lin v^k):=by
  unfold thomas
  rw [lap_lin_pow v _ hv,pp_lin_pow,Nat.succ_sub_one,mul_zero,smul_zero,sub_zero,smul_smul,Nat.cast_succ,pow_two]
theorem second_polar(v x:Vec)(m:ℕ)(a:Fin 4)(hv:dot v v=0):
    thomas (m+2) a (lin x*lin v^(m+1))=
      (m+2:ℂ) • (C (x a)*lin v^(m+1))+
      ((m+2:ℂ)*(m+1)) • (lin x*(C (v a)*lin v^m))-
      (m+1:ℂ) • (C (dot x v)*(X a*lin v^m)):=by
  unfold thomas
  rw [pderiv_mul,pp_lin,pp_lin_pow,lap_lin_times v x m hv,Nat.succ_sub_one,smul_add,mul_smul_comm,smul_smul,mul_smul_comm,smul_smul,Nat.cast_succ]
  simp [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_add,map_ofNat,Nat.cast_succ] <;>ring
#print axioms lap_lin_pow
#print axioms first_polar
#print axioms second_polar
end AdS5CFT4.Protected.HighSpin.Long
