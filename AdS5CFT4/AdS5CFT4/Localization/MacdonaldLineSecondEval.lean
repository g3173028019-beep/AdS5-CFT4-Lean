import AdS5CFT4.Localization.MacdonaldLineRankTwo
import AdS5CFT4.Localization.MacdonaldLineVacuum
/-! # Actual two-shift evaluation at the regular rank-two point
The non-minuscule spherical-DAHA symmetric two-line return coefficient
is decomposed into its top shift and determinant-screened shift.
ArXiv:2606.16660 Eq.(5.65–67), with coordinates in reversed order.
The conjectural physical non-minuscule Nahm-pole identification
is not used as a theorem. -/
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
def kappa(q t:ℝ):ℝ:=(t-q)/(1-q*t)
def topReturn(q t:ℝ):ℝ:=(1+t)*(1-q*t^2)*(1-q)*(1-q^2)/((1-q*t)^2*(1-q^2*t))
private theorem support{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1):
    1-q*t≠0 ∧ 1-q*q*t≠0 ∧ 1-t≠0:=by
  have H:q*t<1:=by nlinarith
  have H2:q*q*t<1:=by
    calc
      _ = q*(q*t):=by ring
      _ < q*1:=mul_lt_mul_of_pos_left H hq
      _ < 1:=by simpa
  exact ⟨(sub_pos.mpr H).ne',(sub_pos.mpr H2).ne',(sub_pos.mpr ht1).ne'⟩
theorem initial_coeffs{t:ℝ}(ht1:t<1):
    A0 t (vacuum t)=0 ∧ A1 t (vacuum t)=1+t:=by
  constructor
  · simp [A0,vacuum]
  · unfold A1 vacuum
    norm_num
    field_simp [sub_ne_zero.mpr ht1.ne]
    <;> ring
theorem forward_two{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1):
    C20 q t (vacuum t)=0 ∧
    C02 q t (vacuum t)=(1+t)*(1-q*t^2)/(1-q*t) ∧
    C11 q t (vacuum t)=t*kappa q t:=by
  obtain ⟨H,_,T⟩:=support hq hq1 ht ht1
  obtain ⟨A,B⟩:=initial_coeffs ht1
  refine ⟨by simp [C20,A],?_,?_⟩
  · rw [C02,B]
    simp only [A1,shift,ite_true,if_pos rfl,show (0:ℕ)≠1 by decide,if_false,vacuum,pow_zero,pow_one]
    have J:q*t-1≠0:=by intro E;apply H;linarith
    have H':1-t*q≠0:=by simpa [mul_comm] using H
    have J':t*q-1≠0:=by simpa [mul_comm] using J
    field_simp [H,J,H',J'] <;> ring
  · rw [C11,A,B,zero_mul,zero_add]
    simp only [A0,shift,ite_true,if_pos rfl,show (0:ℕ)≠1 by decide,if_false,vacuum,pow_zero,pow_one,kappa]
    have H':1-t*q≠0:=by simpa [mul_comm] using H
    field_simp [H,H'] <;> ring
theorem reverse_top{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1):
    C02rev q t (shift (q*q) 1 (vacuum t))=
      (1-q)*(1-q^2)/((1-q*t)*(1-q^2*t)):=by
  obtain ⟨H,H2,T⟩:=support hq hq1 ht ht1
  have H2':1-q^2*t≠0:=by simpa [pow_two] using H2
  unfold C02rev B1
  rw [shift_mul]
  simp only [shift,ite_true,if_pos rfl,show (0:ℕ)≠1 by decide,if_false,vacuum,pow_zero,pow_one]
  have Q:q⁻¹*(q*q)=q:=by field_simp [hq.ne']
  rw [Q]
  field_simp [H,H2,H2',ht.ne',hq.ne'] <;> ring
theorem reverse_screened{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1):
    C11rev q t (shift q 1 (shift q 0 (vacuum t)))=kappa q t/t:=by
  obtain ⟨H,H2,T⟩:=support hq hq1 ht ht1
  have Q:q*t-q≠0:=by
    rw [show q*t-q= -(q*(1-t)) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hq.ne' T)
  have R:q-q*t≠0:=by rw [show q-q*t=q*(1-t) by ring];exact mul_ne_zero hq.ne' T
  have J:B1 t (shift q 1 (shift q 0 (vacuum t)))=0:=by
    simp only [B1,shift,ite_true,if_pos rfl,show (0:ℕ)≠1 by decide,show (1:ℕ)≠0 by decide,if_false,vacuum,pow_zero,pow_one]
    field_simp [R,ht.ne'] <;> ring
  rw [C11rev,J,zero_mul,add_zero]
  simp only [B0,B1,shift,ite_true,if_pos rfl,show (0:ℕ)≠1 by decide,show (1:ℕ)≠0 by decide,if_false,vacuum,pow_zero,pow_one,kappa,mul_one]
  have Q0:q⁻¹*q=1:=inv_mul_cancel₀ hq.ne'
  rw [Q0]
  have H':1-t*q≠0:=by simpa [mul_comm] using H
  have T':t-1≠0:=sub_ne_zero.mpr ht1.ne
  field_simp [H,H',Q,R,T',ht.ne',hq.ne'] <;> ring
theorem second_return{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1):
    secondReturn q t (vacuum t)=topReturn q t+(kappa q t)^2:=by
  obtain ⟨A,B,C⟩:=forward_two hq hq1 ht ht1
  rw [secondReturn,A,B,C,reverse_top hq hq1 ht ht1,reverse_screened hq hq1 ht ht1,zero_mul,zero_add]
  obtain ⟨H,H2,T⟩:=support hq hq1 ht ht1
  have H2':1-q^2*t≠0:=by simpa [pow_two] using H2
  unfold topReturn
  field_simp [H,H2',ht.ne'] <;> ring
#print axioms forward_two
#print axioms second_return
end AdS5CFT4.Localization.MacdonaldLine
