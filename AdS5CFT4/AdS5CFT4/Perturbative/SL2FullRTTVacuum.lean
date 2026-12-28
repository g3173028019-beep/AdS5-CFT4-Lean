import AdS5CFT4.Perturbative.SL2FullRTTExchange

/-! Actual polynomial vacuum and monodromy triangular eigenvalues.
No Bethe ansatz spectral assumptions enter these measurements. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Matrix MvPolynomial Complex

theorem pderiv_first_distinct {n:ℕ}{i j:Fin n}(h:i≠j)(a b:Fin 2)(f:P n):
    pderiv i (J j a b f)=J j a b (pderiv i f):=by
  rw [J_coeff,firstOrder_apply,firstOrder_apply]
  obtain ⟨A,B⟩:=coeff_distinct h a b
  simp only [map_add,pderiv_mul,A,B,zero_mul,zero_add,pderiv_comm i j]

theorem pderiv_Lax_distinct {n:ℕ}{i j:Fin n}(h:i≠j)(u:ℂ)(a b:Fin 2)(f:P n):
    pderiv i (Lax j u a b f)=Lax j u a b (pderiv i f):=by
  simp only [Lax,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,smul_eq_C_mul,pderiv_mul,pderiv_C,zero_mul,zero_add,
    pderiv_first_distinct h]

theorem tail_independent {n:ℕ}(i:Fin n)(s:List (Fin n))(h:i∉s)(u:ℂ)(a b:Fin 2):
    pderiv i (mono s u a b 1)=0:=by
  induction s generalizing a b with
  | nil =>
    by_cases E:a=b <;> simp [mono_nil,Matrix.one_apply,E]
  | cons j t ih =>
    have H:i≠j ∧ i∉t:=by simpa using h
    rw [mono_cons,Matrix.mul_apply,Fin.sum_univ_two]
    simp only [LinearMap.add_apply,Module.End.mul_apply,map_add,pderiv_Lax_distinct H.1]
    rw [ih H.2 0 b,ih H.2 1 b,map_zero,map_zero,add_zero]

theorem L00_independent {n:ℕ}(i:Fin n)(u:ℂ)(f:P n)(h:pderiv i f=0):
    Lax i u 0 0 f=(u+I/2) • f:=by
  simp [Lax,delta,J,j0_apply,h,←smul_eq_C_mul,smul_smul,add_smul,div_eq_mul_inv]

theorem L11_independent {n:ℕ}(i:Fin n)(u:ℂ)(f:P n)(h:pderiv i f=0):
    Lax i u 1 1 f=(u-I/2) • f:=by
  simp [Lax,delta,J,j0_apply,h,←smul_eq_C_mul,smul_smul,add_smul,neg_smul,div_eq_mul_inv,sub_eq_add_neg]

theorem L01_independent {n:ℕ}(i:Fin n)(u:ℂ)(f:P n)(h:pderiv i f=0):
    Lax i u 0 1 f=0:=by
  simp [Lax,delta,J,jm_apply,h]

theorem actual_vacuum_eigenvalues {n:ℕ}(s:List (Fin n))(hs:s.Nodup)(u:ℂ):
    Arow s u 1=(u+I/2)^s.length • (1:P n) ∧
    Drow s u 1=(u-I/2)^s.length • (1:P n) ∧ mono s u 0 1 1=0:=by
  induction s with
  | nil => simp [Arow,Drow,mono_nil,Matrix.one_apply]
  | cons i t ih =>
    obtain ⟨H,T⟩:=List.nodup_cons.mp hs
    obtain ⟨A,D,B⟩:=ih T
    change mono t u 0 0 1=_ at A
    change mono t u 1 1 1=_ at D
    simp only [Arow,Drow,mono_cons,Matrix.mul_apply,Fin.sum_univ_two,
      LinearMap.add_apply,Module.End.mul_apply,List.length_cons]
    rw [L00_independent i u _ (tail_independent i t H u 0 0),
      L01_independent i u _ (tail_independent i t H u 1 0),
      L11_independent i u _ (tail_independent i t H u 1 1),B,map_zero,zero_add,
      L01_independent i u _ (tail_independent i t H u 1 1),
      map_zero,add_zero]
    rw [A,D,smul_smul,smul_smul]
    simp [pow_succ,mul_comm]

#print axioms tail_independent
#print axioms actual_vacuum_eigenvalues
end AdS5CFT4.Perturbative.SL2.FullRTT
