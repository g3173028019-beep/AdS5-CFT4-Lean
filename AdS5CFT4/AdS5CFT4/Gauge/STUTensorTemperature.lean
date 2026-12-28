import AdS5CFT4.Gauge.STUTensorCompact
/-! The strict compact-kernel positivity condition is exactly the
physical nonextremal Hawking-temperature condition of the independently
measured STU horizon, and it selects a true full exterior D>0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Real AdS5CFT4.Moduli.STU

theorem horizon_temp_actual {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i):
    Temp Q L h=h*(2+s1 Q h-s3 Q h)/(2*π*L^2*sqrt (g Q h 1)):=by
  have P0:P Q h=h^6*g Q h 1:=by unfold P B g a;field_simp [hp.ne'] <;>ring
  have E:entropy0 Q h=h^3*sqrt (g Q h 1):=by
    unfold entropy0;rw [P0,sqrt_mul (by positivity:0≤h^6),show h^6=(h^3)^2 by ring,sqrt_sq (by positivity)]
  have A:P Q h*c Q h-horizonM Q h=h^4*(2+s1 Q h-s3 Q h):=by
    unfold P c w B horizonM s1 s3 a
    have b0:0<h^2+Q 0:=by positivity [qp 0]
    have b1:0<h^2+Q 1:=by positivity [qp 1]
    have b2:0<h^2+Q 2:=by positivity [qp 2]
    field_simp [hp.ne',b0.ne',b1.ne',b2.ne'] <;> simp [P,B] <;>ring
  unfold Temp
  rw [A,E]
  field_simp [hp.ne',lp.ne',pi_ne_zero,(sqrt_pos.mpr (g_pos qp h 1)).ne'] <;>ring

theorem physical_nonextremality_iff {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i):
    0<Temp Q L h↔0<2+s1 Q h-s3 Q h:=by
  rw [horizon_temp_actual lp hp qp]
  have D:0<2*π*L^2*sqrt (g Q h 1):=by positivity [sqrt_pos.mpr (g_pos qp h 1)]
  rw [div_pos_iff_of_pos_right D,mul_pos_iff_of_pos_left hp]

theorem actual_full_exterior {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (th:0<2+s1 Q h-s3 Q h):
    0<AdS5CFT4.Moduli.STU.D Q (horizonM Q h) r:=by
  have rp:=hp.trans hr
  have yp:0<h/r:=by positivity
  have yl:h/r<1:=(div_lt_one rp).mpr hr
  have E:=actual_lapse_compact lp hp qp yp
  have R:h/(h/r)=r:=by field_simp [hp.ne',rp.ne']
  rw [R] at E
  have W:0<lapseC Q L h (h/r):=by
    unfold lapseC;positivity [g_pos qp h (h/r),b_pos qp h th yp.le yl.le]
  have pos:(0:ℝ)<(h/r)^2/h*fEF Q (horizonM Q h) L r/cEF Q r:=by rw [←E];positivity [sub_pos.mpr yl]
  have C:0<cEF Q r:=by unfold cEF;positivity [root_pos Q r]
  have Y:0<(h/r)^2/h:=by positivity
  have F:0<fEF Q (horizonM Q h) L r:=
    (mul_pos_iff_of_pos_left Y).mp ((div_pos_iff_of_pos_right C).mp pos)
  unfold fEF at F
  exact (div_pos_iff_of_pos_right (by positivity [root_pos Q r])).mp F

#print axioms physical_nonextremality_iff
#print axioms actual_full_exterior
end AdS5CFT4.Gauge.STUTensor
