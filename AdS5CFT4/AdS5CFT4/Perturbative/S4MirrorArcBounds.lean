import AdS5CFT4.Perturbative.S4MirrorRegularity
/-! # Uniform complex large-radius bound of the actual S=4 rational kernel
The four real roots of the measured Baxter polynomial imply explicit
lower bounds on every shifted factor, including on the upper semicircle.
This supplies the analytic decay needed for contour closure, not a
formal residue theorem or an assertion of dynamical-pole cancellation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex

theorem norm_add_lower(z w:ℂ):‖z‖-‖w‖≤‖z+w‖:=by
  have H:=norm_sub_le (z+w) w
  rw [add_sub_cancel_right] at H
  linarith
theorem norm_sub_lower(z w:ℂ):‖z‖-‖w‖≤‖z-w‖:=by
  simpa [sub_eq_add_neg] using norm_add_lower z (-w)

theorem hi_unit:aHi≤1:=by
  have H:=aHi_sq
  have U:rHi<1:=by unfold rHi;linarith [disc_small]
  nlinarith [hiLo_pos.1,hiLo_pos.2,sq_nonneg (aHi-1)]
theorem lo_unit:aLo≤1:=hiLo_pos.2.le.trans hi_unit
theorem norm_hi:‖(aHi:ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hiLo_pos.1.trans hiLo_pos.2).le];exact hi_unit
theorem norm_lo:‖(aLo:ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hiLo_pos.1.le];exact lo_unit

theorem P_lower {z:ℂ}{r:ℝ}(R0:0≤r)(H:r+1≤‖z‖):r^4≤‖P z‖:=by
  have a:r≤‖z-(aHi:ℂ)‖:=by linarith [norm_sub_lower z (aHi:ℂ),norm_hi]
  have b:r≤‖z+(aHi:ℂ)‖:=by linarith [norm_add_lower z (aHi:ℂ),norm_hi]
  have c:r≤‖z-(aLo:ℂ)‖:=by linarith [norm_sub_lower z (aLo:ℂ),norm_lo]
  have d:r≤‖z+(aLo:ℂ)‖:=by linarith [norm_add_lower z (aLo:ℂ),norm_lo]
  have E:r^4≤‖z-(aHi:ℂ)‖*‖z+(aHi:ℂ)‖*‖z-(aLo:ℂ)‖*‖z+(aLo:ℂ)‖:=by
    simpa only [pow_succ,pow_zero,one_mul] using
      mul_le_mul (mul_le_mul (mul_le_mul a b R0 (norm_nonneg _)) c R0 (by positivity)) d R0 (by positivity)
  rw [P_measured,Q4_factor]
  simp only [norm_mul]
  norm_num
  exact E.trans (by
    have H:1≤(35/12:ℝ):=by norm_num
    simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right H (by positivity :
       0≤‖z-(aHi:ℂ)‖*‖z+(aHi:ℂ)‖*‖z-(aLo:ℂ)‖*‖z+(aLo:ℂ)‖))

theorem shifted_P_lower {q w:ℂ}(H:‖w‖+2≤‖q‖/2):
    (‖q‖/4)^4≤‖P ((q+w)/2)‖:=by
  apply P_lower (by positivity)
  rw [norm_div]
  norm_num
  linarith [norm_add_lower q w]

theorem shifted_norm {Q:ℝ}(H:1≤Q):
    ‖I*((Q:ℂ)-1)‖=Q-1∧‖I*((Q:ℂ)+1)‖=Q+1:=by
  constructor
  · rw [norm_mul,norm_I,one_mul,show (Q:ℂ)-1=((Q-1:ℝ):ℂ) by push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  · rw [norm_mul,norm_I,one_mul,show (Q:ℂ)+1=((Q+1:ℝ):ℂ) by push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]

theorem R_lower {Q:ℝ}(H:1≤Q){q:ℂ}(L:2*(Q+3)≤‖q‖):
    (‖q‖/4)^16≤‖R Q q‖:=by
  obtain ⟨M,P⟩:=shifted_norm H
  have a:(‖q‖/4)^4≤‖S4Mirror.P ((q-I*((Q:ℂ)-1))/2)‖:=by
    rw [sub_eq_add_neg];apply shifted_P_lower
    rw [norm_neg,M];linarith
  have b:(‖q‖/4)^4≤‖S4Mirror.P ((q+I*((Q:ℂ)-1))/2)‖:=by
    apply shifted_P_lower;rw [M];linarith
  have c:(‖q‖/4)^4≤‖S4Mirror.P ((q+I*((Q:ℂ)+1))/2)‖:=by
    apply shifted_P_lower;rw [P];linarith
  have d:(‖q‖/4)^4≤‖S4Mirror.P ((q-I*((Q:ℂ)+1))/2)‖:=by
    rw [sub_eq_add_neg];apply shifted_P_lower;rw [norm_neg,P];linarith
  unfold R
  simp only [norm_mul]
  have E:=mul_le_mul (mul_le_mul (mul_le_mul a b (by positivity) (norm_nonneg _)) c (by positivity) (by positivity)) d (by positivity) (by positivity)
  convert E using 1 <;>ring

theorem D_lower {Q:ℝ}(H:0≤Q){q:ℂ}(L:2*Q≤‖q‖):(‖q‖/2)^2≤‖D Q q‖:=by
  have E:D Q q=(q-I*(Q:ℂ))*(q+I*(Q:ℂ)):=by unfold D;ring_nf;rw [I_sq];ring
  have Z:‖I*(Q:ℂ)‖=Q:=by rw [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg H]
  have A:‖q‖/2≤‖q-I*(Q:ℂ)‖:=by linarith [norm_sub_lower q (I*(Q:ℂ)),Z]
  have B:‖q‖/2≤‖q+I*(Q:ℂ)‖:=by linarith [norm_add_lower q (I*(Q:ℂ)),Z]
  rw [E,norm_mul,pow_two]
  exact mul_le_mul A B (by positivity) (norm_nonneg _)

theorem A_upper {Q:ℝ}(H:0≤Q){q:ℂ}(L:Q≤‖q‖)(U:1≤‖q‖):‖A Q q‖≤3*‖q‖^2:=by
  have A0:=norm_sub_le ((460:ℂ)+35*(Q:ℂ)^2) (105*q^2)
  have A1:=norm_add_le (460:ℂ) (35*(Q:ℂ)^2)
  have Q2:Q^2≤‖q‖^2:=pow_le_pow_left₀ H L 2
  have R2:1≤‖q‖^2:=by simpa using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) U 2
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg H] at A0 A1
  norm_num at A0 A1
  unfold A
  rw [norm_div]
  norm_num
  linarith

theorem C_upper {Q:ℝ}(H:0≤Q){q:ℂ}(L:Q≤‖q‖)(U:1≤‖q‖):‖numFactor Q q‖≤8*‖q‖^4:=by
  have D0:‖D Q q‖≤2*‖q‖^2:=by
    have J:=norm_add_le (q^2) ((Q:ℂ)^2)
    have Q2:Q^2≤‖q‖^2:=pow_le_pow_left₀ H L 2
    simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg H] at J
    unfold D
    linarith
  have R4:1≤‖q‖^4:=by simpa using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) U 4
  have E:=norm_sub_le (A Q q*D Q q) (2:ℂ)
  simp only [norm_mul] at E
  norm_num at E
  have F:=mul_le_mul (A_upper H L U) D0 (norm_nonneg _) (by positivity : 0≤3*‖q‖^2)
  unfold numFactor
  nlinarith [F]

theorem rational_large_bound {Q:ℝ}(H:1≤Q){q:ℂ}(L:2*(Q+3)≤‖q‖):
    ‖rationalKernel Q q‖≤(2:ℝ)^50*Q^2/‖q‖^16:=by
  let r:=‖q‖
  have R0:0<r:=by dsimp [r];linarith
  have R1:1≤r:=by dsimp [r];linarith
  have Q0:0≤Q:=by linarith
  have DD:(r/2)^8≤‖D Q q‖^4:=by
    have E:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤(r/2)^2) (D_lower Q0 (by linarith : 2*Q≤‖q‖)) 4
    convert E using 1 <;>ring
  have RR:(r/4)^16≤‖R Q q‖:=R_lower H L
  have Den:(r/2)^8*(r/4)^16≤‖D Q q‖^4*‖R Q q‖:=mul_le_mul DD RR (by positivity) (by positivity)
  have N:‖numFactor Q q‖≤8*r^4:=C_upper Q0 (by linarith : Q≤‖q‖) R1
  have NN:‖numFactor Q q‖^2≤(8*r^4)^2:=pow_le_pow_left₀ (norm_nonneg _) N 2
  have DenPos:0<(r/2)^8*(r/4)^16:=by positivity
  unfold rationalKernel
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Q0]
  norm_num
  calc
    _≤16*Q^2*(8*r^4)^2/(‖D Q q‖^4*‖R Q q‖):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left NN (by positivity)) (by positivity)
    _≤16*Q^2*(8*r^4)^2/((r/2)^8*(r/4)^16):=
      div_le_div_of_nonneg_left (by positivity) DenPos Den
    _=_:=by change _=1125899906842624*Q^2/r^16;field_simp [R0.ne'] <;>ring

end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.R_lower
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.rational_large_bound
