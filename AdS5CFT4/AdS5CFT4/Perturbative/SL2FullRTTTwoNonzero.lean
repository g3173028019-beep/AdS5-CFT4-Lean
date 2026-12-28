import AdS5CFT4.Perturbative.SL2FullRTTTwoState

/-! Independent nonzero of the same polynomial monodromy state, with
two impurities measured by twice differentiating the first site.
This avoids assuming the earlier path-state identification. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Matrix MvPolynomial Complex

theorem pderiv_mono_tail {n:ℕ}(i:Fin n)(s:List (Fin n))(h:i∉s)(u:ℂ)(a b:Fin 2)(f:P n):
    pderiv i (mono s u a b f)=mono s u a b (pderiv i f):=by
  induction s generalizing a b with
  | nil => by_cases E:a=b <;> simp [mono_nil,Matrix.one_apply,E]
  | cons j t ih =>
    have H:i≠j ∧ i∉t:=by simpa using h
    rw [mono_cons,Matrix.mul_apply,Fin.sum_univ_two]
    simp only [LinearMap.add_apply,Module.End.mul_apply,map_add,pderiv_Lax_distinct H.1,ih H.2]

theorem Crow_cons_apply {n:ℕ}(i:Fin n)(s:List (Fin n))(u:ℂ)(f:P n):
    Crow (i::s) u f=Lax i u 1 0 (Arow s u f)+Lax i u 1 1 (Crow s u f):=by
  simp [Crow,Arow,mono_cons,Matrix.mul_apply,Fin.sum_univ_two,Module.End.mul_apply]

theorem L10_apply {n:ℕ}(i:Fin n)(u:ℂ)(f:P n):
    Lax i u 1 0 f=C I*(X i^2*pderiv i f+X i*f):=by
  simp [Lax,delta,J,jp_apply,smul_eq_C_mul,mul_add]

theorem L11_apply {n:ℕ}(i:Fin n)(u:ℂ)(f:P n):
    Lax i u 1 1 f=C (u-I/2)*f-C I*X i*pderiv i f:=by
  simp [Lax,delta,J,j0_apply,smul_eq_C_mul,map_sub,map_div₀]
  ring_nf
  rw [mul_assoc f,←map_mul]

theorem pd_L10_const {n:ℕ}(i:Fin n)(u:ℂ)(f:P n)(H:pderiv i f=0):
    pderiv i (Lax i u 1 0 f)=C I*f:=by
  rw [L10_apply,H]
  simp [pderiv_mul,H]

theorem pd2_L10_affine {n:ℕ}(i:Fin n)(u:ℂ)(f:P n)(H:pderiv i (pderiv i f)=0):
    pderiv i (pderiv i (Lax i u 1 0 f))=C (4*I)*pderiv i f:=by
  rw [L10_apply]
  simp only [pderiv_mul,map_add,pderiv_C,pderiv_pow,pderiv_X_self,H,map_zero,zero_mul,mul_zero,
    zero_add,add_zero,Nat.reduceSub,pow_one,one_mul,mul_one,map_ofNat]
  have E:pderiv i ((2:ℕ):P n)=0:=by rw [←map_natCast (C:ℂ →+* P n),pderiv_C]
  rw [E,zero_mul,zero_add,map_mul,map_ofNat]
  ring

theorem pd2_L11_affine {n:ℕ}(i:Fin n)(u:ℂ)(f:P n)(H:pderiv i (pderiv i f)=0):
    pderiv i (pderiv i (Lax i u 1 1 f))=0:=by
  rw [L11_apply]
  simp [pderiv_mul,H]

theorem actual_C_vac_first_derivative {n:ℕ}(i:Fin n)(s:List (Fin n))(hs:s.Nodup)
    (h:i∉s)(u:ℂ):
    pderiv i (Crow (i::s) u 1)=C (I*vacA s.length u):=by
  rw [Crow_cons_apply,map_add]
  unfold Arow Crow
  rw [pd_L10_const i u _ (tail_independent i s h u 0 0),
      L11_independent i u _ (tail_independent i s h u 1 0),smul_eq_C_mul,pderiv_mul,pderiv_C,
      show pderiv i (mono s u 1 0 1)=0 from tail_independent i s h u 1 0]
  simp only [zero_mul,mul_zero,add_zero,zero_add]
  rw [show mono s u 0 0 1=vacA s.length u • (1:P n) from (actual_vacuum_eigenvalues s hs u).1,smul_eq_C_mul,mul_one,←map_mul]

theorem actual_two_first_second_derivative {n:ℕ}(i:Fin n)(s:List (Fin n))(hs:s.Nodup)
    (h:i∉s)(v w:ℂ):
    pderiv i (pderiv i (stateTwo (i::s) v w))=C (-4*vacA s.length v*vacA s.length w):=by
  have D:=actual_C_vac_first_derivative i s hs h w
  have Z:pderiv i (pderiv i (Crow (i::s) w 1))=0:=by rw [D,pderiv_C]
  -- use the true tail commutation on both applications of ∂, and
  -- actual vacuum evaluation on the derivative, which is constant.
  unfold stateTwo
  rw [Crow_cons_apply,map_add,map_add]
  have E(a b:Fin 2):pderiv i (pderiv i (mono s v a b (Crow (i::s) w 1)))=0:=by
    rw [pderiv_mono_tail i s h,pderiv_mono_tail i s h,Z,map_zero]
  change pderiv i (pderiv i (Lax i v 1 0 (mono s v 0 0 (Crow (i::s) w 1))))+
    pderiv i (pderiv i (Lax i v 1 1 (mono s v 1 0 (Crow (i::s) w 1))))=_
  rw [pd2_L10_affine i v _ (E 0 0),pd2_L11_affine i v _ (E 1 0),add_zero]
  change C (4*I)*pderiv i (mono s v 0 0 (Crow (i::s) w 1))=_
  rw [pderiv_mono_tail i s h,D]
  rw [show (C (I*vacA s.length w):P n)=(I*vacA s.length w) • (1:P n) by simp [smul_eq_C_mul]]
  rw [map_smul,show mono s v 0 0 1=vacA s.length v • (1:P n) from (actual_vacuum_eigenvalues s hs v).1]
  simp only [smul_eq_C_mul,mul_one,←map_mul]
  congr 1
  calc
    _ = (4:ℂ)*(I*I)*vacA s.length v*vacA s.length w:=by ring
    _ = _:=by rw [I_mul_I];ring

#print axioms actual_two_first_second_derivative
end AdS5CFT4.Perturbative.SL2.FullRTT
