import AdS5CFT4.Localization.OrdinaryLineLogCutoff
/-! The finite-cutoff cotangent subtraction differs from the
local short-arc power/log counterterm by a quantity tending
to zero. Thus the finite response is not obtained by choosing
an arbitrary finite subtraction. Bounds use the genuine
elementary sine/cosine remainders at positive a≤1. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.OrdinaryWeak

theorem small_sin{a:ℝ}(A:0<a)(B:a≤1):a/2 ≤ sin a ∧ sin a ≤ a:=by
  have H:=sin_ge_sub_cube A.le
  have T:a^3≤a:=by nlinarith only [mul_nonneg A.le (show 0≤1-a^2 by nlinarith)]
  exact ⟨by linarith, (sin_lt A).le⟩

theorem cot_error{a:ℝ}(A:0<a)(B:a≤1):|ct a-1/a|≤4*a/3:=by
  have ⟨S,T⟩:=small_sin A B
  have Sp:0<sin a:=by linarith
  have E:ct a-1/a=(a*(cos a-1)+(a-sin a))/(a*sin a):=by
    unfold ct
    field_simp [A.ne',Sp.ne'];ring
  have C:|cos a-1|≤a^2/2:=by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one a))]
    linarith [one_sub_sq_div_two_le_cos (x:=a)]
  have D:|a-sin a|≤a^3/6:=by
    rw [abs_of_nonneg (sub_nonneg.mpr T)]
    linarith [sin_ge_sub_cube A.le]
  rw [E,abs_div,abs_of_pos (mul_pos A Sp)]
  apply (div_le_iff₀ (mul_pos A Sp)).2
  calc _≤|a*(cos a-1)|+|a-sin a|:=abs_add_le _ _
       _≤a*(a^2/2)+a^3/6:=by rw [abs_mul,abs_of_pos A];exact add_le_add (mul_le_mul_of_nonneg_left C A.le) D
       _≤_:=by
          have H:=mul_le_mul_of_nonneg_left S (show 0≤(4/3:ℝ)*a^2 by positivity)
          nlinarith only [H]

theorem cot_abs{a:ℝ}(A:0<a)(B:a≤1):|ct a|≤2/a:=by
  have ⟨S,T⟩:=small_sin A B
  have Sp:0<sin a:=by linarith
  unfold ct
  rw [abs_div,abs_of_pos Sp]
  apply (div_le_iff₀ Sp).2
  have H:1≤2/a*sin a:=by rw [div_mul_eq_mul_div,le_div_iff₀ A];linarith
  exact (abs_cos_le_one _).trans H

theorem logChord_error{a:ℝ}(A:0<a)(B:a≤1):|logChord a-log (2*a)|≤a^2/3:=by
  have ⟨S,T⟩:=small_sin A B
  have Sp:0<sin a:=by linarith
  let r:=sin a/a
  have R:0<r:=div_pos Sp A
  have R0:1/2≤r:= (le_div_iff₀ A).mpr (by linarith)
  have R1:r≤1:=(div_le_iff₀ A).mpr (by simpa using T)
  have E:logChord a-log (2*a)=log r:=by
    unfold logChord r
    rw [log_div Sp.ne' A.ne',log_mul (by norm_num) Sp.ne',log_mul (by norm_num) A.ne']
    ring
  rw [E,abs_of_nonpos (log_nonpos R.le R1),←log_inv]
  calc _≤r⁻¹-1:=log_le_sub_one_of_pos (inv_pos.mpr R)
       _≤a^2/3:=by
          rw [show r⁻¹-1=(1-r)/r by field_simp [R.ne'],(div_le_iff₀ R)]
          have H:1-r≤a^2/6:=by
            unfold r
            rw [show 1-sin a/a=(a-sin a)/a by field_simp [A.ne'],div_le_iff₀ A]
            nlinarith only [sin_ge_sub_cube A.le]
          have G:=mul_le_mul_of_nonneg_left R0 (sq_nonneg a)
          nlinarith only [H,G]

theorem logarithm_local_bound{a:ℝ}(A:0<a)(B:a≤1):
    |ct a*(logChord a+1)-(1/a)*(log (2*a)+1)|≤
      (4*a/3)*(|log (2*a)|+1)+2*a/3:=by
  have E:ct a*(logChord a+1)-(1/a)*(log (2*a)+1)=
      (ct a-1/a)*(log (2*a)+1)+ct a*(logChord a-log (2*a)):=by ring
  rw [E]
  calc _≤|(ct a-1/a)*(log (2*a)+1)|+|ct a*(logChord a-log (2*a))|:=abs_add_le _ _
       _≤(4*a/3)*(|log (2*a)|+1)+(2/a)*(a^2/3):=by
          simp only [abs_mul]
          apply add_le_add
          · apply mul_le_mul (cot_error A B) _ (abs_nonneg _) (by positivity)
            exact (abs_add_le _ _).trans (by norm_num)
          · exact mul_le_mul (cot_abs A B) (logChord_error A B) (abs_nonneg _) (by positivity)
       _=_:=by field_simp [A.ne'] <;>ring

theorem local_log_limit:
    Tendsto (fun a:ℝ=>ct a*(logChord a+1)-(1/a)*(log (2*a)+1)) (𝓝[>]0) (𝓝 0):=by
  have H:Tendsto (fun a:ℝ=>log a*a) (𝓝[>]0) (𝓝 0):=by
    simpa only [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one
  have T:Tendsto (fun a:ℝ=>log (2*a)*a) (𝓝[>]0) (𝓝 0):=by
    have V:=((continuous_id.continuousAt (x:=(0:ℝ))).tendsto.const_mul (log 2)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have E:=V.add H
    simp only [id_eq,mul_zero,zero_add,add_zero] at E
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with a A
    rw [log_mul (by norm_num) (show a≠0 from (show 0<a from A).ne')]
    ring
  have T1:Tendsto (fun a:ℝ=>a*|log (2*a)|) (𝓝[>]0) (𝓝 0):=by
    have F:=T.norm
    simp only [norm_zero] at F
    apply F.congr'
    filter_upwards [self_mem_nhdsWithin] with a A
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<a from A)]
    ring
  have T0:Tendsto (fun a:ℝ=>a) (𝓝[>]0) (𝓝 0):=continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun a:ℝ=>(4*a/3)*(|log (2*a)|+1)+2*a/3) (𝓝[>]0) (𝓝 0):=by
    have E:=((T1.add T0).const_mul (4/3)).add (T0.const_mul (2/3))
    convert E using 1 <;> first | funext;ring | norm_num
  apply squeeze_zero_norm' _ B
  have Z:∀ᶠ a in 𝓝 (0:ℝ),a∈Iio 1:= Iio_mem_nhds zero_lt_one
  filter_upwards [self_mem_nhdsWithin,Z.filter_mono nhdsWithin_le_nhds] with a A B
  rw [Real.norm_eq_abs]
  exact logarithm_local_bound A B.le

theorem local_cot_limit:
    Tendsto (fun a=>ct a-1/a) (𝓝[>]0) (𝓝 0):=by
  have T:Tendsto (fun a:ℝ=>4*a/3) (𝓝[>]0) (𝓝 0):=by
    have C:ContinuousAt (fun a:ℝ=>4*a/3) 0:=by fun_prop
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply squeeze_zero_norm' _ T
  have Z:∀ᶠ a in 𝓝 (0:ℝ),a∈Iio 1:=Iio_mem_nhds zero_lt_one
  filter_upwards [self_mem_nhdsWithin,Z.filter_mono nhdsWithin_le_nhds] with a A B
  rw [Real.norm_eq_abs]
  exact cot_error A B.le

def localLog(a:ℝ):ℝ:=(-4*π)*(1/a)*(log (2*a)+1)

theorem local_counterterm_response:
    Tendsto (fun a=>logResponse a-localLog a) (𝓝[>]0) (𝓝 (2*π^2)):=by
  have H:=finite_log_response.add (local_log_limit.const_mul (-4*π))
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards with a
  unfold localLog logCounterterm
  ring

theorem local_perimeter_response(lam z:ℝ):
    Tendsto (fun a=>oneGluon lam z a-lam/(8*π)*(z^2-1)/a) (𝓝[>]0) (𝓝 (lam/8)):=by
  have H:=(actual_one_loop lam z).add (local_cot_limit.const_mul (lam/(8*π)*(z^2-1)))
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards with a
  unfold perimeter
  ring

#print axioms local_counterterm_response
#print axioms local_perimeter_response
#print axioms logarithm_local_bound
#print axioms local_log_limit
end AdS5CFT4.Localization.OrdinaryWeak
