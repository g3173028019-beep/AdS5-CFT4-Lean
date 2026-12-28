import AdS5CFT4.Gauge.OpticalSphereAngle
/-! Static global Schwarzschild-AdS5 optical geometry. In
dimensionless L=1 units the actual external metric pair is
-f dτ²+dr²/f+r² dΩ₃², f=1+r²−μ/r². The pure-AdS optical
hemisphere is measured by a genuine unit-sphere embedding,
then compare the true null time density for μ≥0. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOptical
open Real Set
open scoped InnerProductSpace
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
def f0(r:ℝ):ℝ:=1+r^2
def f(μ r:ℝ):ℝ:=f0 r-μ/r^2
def c(r:ℝ):ℝ:=1/sqrt (f0 r)
def sinRad(r:ℝ):ℝ:=r*c r
def cd(r:ℝ):ℝ:= -r/(f0 r*sqrt (f0 r))
def sd(r:ℝ):ℝ:=1/(f0 r*sqrt (f0 r))
def opt(e n:E)(r:ℝ):E:=c r • e+sinRad r • n
def optD(e n v:E)(r d:ℝ):E:=(cd r*d) • e+(sd r*d) • n+sinRad r • v
theorem f0_pos(r:ℝ):0<f0 r:=by unfold f0;positivity
theorem c_jet(r:ℝ):HasDerivAt c (cd r) r:=by
  have F:=f0_pos r
  have J:=(((hasDerivAt_pow 2 r).const_add 1).sqrt F.ne')
  apply ((hasDerivAt_const r (1:ℝ)).div J (sqrt_pos.mpr F).ne').congr_deriv
  unfold cd f0
  norm_num
  field_simp [(sqrt_pos.mpr F).ne',F.ne']
  rw [sq_sqrt (show 0≤1+r^2 by positivity)]
theorem s_jet(r:ℝ):HasDerivAt sinRad (sd r) r:=by
  have F:=f0_pos r
  apply ((hasDerivAt_id' r).mul (c_jet r)).congr_deriv
  unfold c cd sd f0
  field_simp [(sqrt_pos.mpr F).ne',F.ne'] <;>ring
theorem metric_squares(r:ℝ):c r^2+sinRad r^2=1∧cd r^2+sd r^2=(f0 r)⁻¹^2∧sinRad r^2=r^2/f0 r:=by
  have F:=f0_pos r
  have S:=sqrt_pos.mpr F
  unfold c sinRad cd sd
  simp only [c,div_pow,mul_pow,even_two.neg_pow,sq_sqrt F.le,one_pow,one_div]
  unfold f0
  constructor
  · field_simp [F.ne'] <;>rw [sq_sqrt (show 0≤1+r^2 by positivity)] <;>ring
  · constructor <;>field_simp [F.ne'] <;>rw [sq_sqrt (show 0≤1+r^2 by positivity)] <;>ring
private theorem two_norm {e n:E}(he:‖e‖=1)(hn:‖n‖=1)(orth:⟪e,n⟫_ℝ=0)(a b:ℝ):
    ‖a • e+b • n‖^2=a^2+b^2:=by
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,orth,he,hn]
  simp [Real.norm_eq_abs,sq_abs]
theorem unit_opt {e n:E}(he:‖e‖=1)(hn:‖n‖=1)(orth:⟪e,n⟫_ℝ=0)(r:ℝ):
    ‖opt e n r‖=1:=by
  have H:=two_norm he hn orth (c r) (sinRad r)
  rw [(metric_squares r).1] at H
  unfold opt
  nlinarith [norm_nonneg (c r • e+sinRad r • n)]
theorem actual_opt_jet {r:ℝ→ℝ}{n:ℝ→E}{t d:ℝ}{v e:E}
    (R:HasDerivAt r d t)(N:HasDerivAt n v t):
    HasDerivAt (fun t=>opt e (n t) (r t)) (optD e (n t) v (r t) d) t:=by
  have C:HasDerivAt (fun t=>c (r t)) (cd (r t)*d) t:=(c_jet (r t)).comp t R
  have S:HasDerivAt (fun t=>sinRad (r t)) (sd (r t)*d) t:=(s_jet (r t)).comp t R
  apply ((C.smul_const e).add (S.smul N)).congr_deriv
  unfold optD
  abel
theorem actual_opt_norm {e n v:E}(he:‖e‖=1)(hn:‖n‖=1)(orth:⟪e,n⟫_ℝ=0)
    (ev:⟪e,v⟫_ℝ=0)(nv:⟪n,v⟫_ℝ=0)(r d:ℝ):
    ‖optD e n v r d‖^2=d^2/f0 r^2+(r^2/f0 r)*‖v‖^2:=by
  unfold optD
  rw [norm_add_sq_real,two_norm he hn orth,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,ev,nv,norm_smul]
  simp [Real.norm_eq_abs,sq_abs,mul_pow]
  have H:cd r^2+sd r^2=(f0 r)⁻¹^2:=(metric_squares r).2.1
  have J: (sinRad r)^2=r^2/f0 r:=(metric_squares r).2.2
  rw [J]
  rw [show d^2/f0 r^2=d^2*(f0 r)⁻¹^2 by ring]
  linear_combination d^2*H
def physicalSpeedSq(μ r d w:ℝ):ℝ:=d^2/f μ r^2+r^2/f μ r*w^2
theorem optical_compare {μ r d:ℝ}(hμ:0≤μ)(hr:0<r)(hf:0<f μ r)(w:ℝ):
    d^2/f0 r^2+(r^2/f0 r)*w^2≤physicalSpeedSq μ r d w:=by
  have H:f μ r≤f0 r:=by unfold f;exact sub_le_self _ (by positivity)
  unfold physicalSpeedSq
  apply add_le_add
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hf) (pow_le_pow_left₀ hf.le H 2)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hf H) (sq_nonneg _)
theorem optical_strict {μ r d:ℝ}(hμ:0<μ)(hr:0<r)(hf:0<f μ r){w:ℝ}(hne:d≠0∨w≠0):
    d^2/f0 r^2+(r^2/f0 r)*w^2<physicalSpeedSq μ r d w:=by
  have H:f μ r<f0 r:=by unfold f;exact sub_lt_self _ (div_pos hμ (sq_pos_of_pos hr))
  have a:=div_le_div_of_nonneg_left (sq_nonneg d) (sq_pos_of_pos hf) (pow_le_pow_left₀ hf.le H.le 2)
  have b:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg r) hf H.le) (sq_nonneg w)
  unfold physicalSpeedSq
  rcases hne with h|h
  · exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_left (sq_pos_of_ne_zero h) (sq_pos_of_pos hf)
      (pow_lt_pow_left₀ H hf.le (by decide:2≠0))) b
  · exact add_lt_add_of_le_of_lt a (mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (sq_pos_of_pos hr) hf H)
      (sq_pos_of_ne_zero h))
/-- Actual future null density in the static 5D metric. -/
def nullQuad(μ r dt dr w:ℝ):ℝ:= -f μ r*dt^2+dr^2/f μ r+r^2*w^2
theorem actual_null_time {μ r dt dr w:ℝ}(hf:0<f μ r)(dt0:0≤dt)(h:nullQuad μ r dt dr w=0):
    dt=sqrt (physicalSpeedSq μ r dr w):=by
  unfold nullQuad at h
  unfold physicalSpeedSq
  have E:dt^2=dr^2/f μ r^2+r^2/f μ r*w^2:=by
    field_simp [hf.ne'] at h ⊢
    nlinarith
  rw [←E,sqrt_sq dt0]
#print axioms unit_opt
#print axioms actual_opt_jet
#print axioms actual_opt_norm
#print axioms optical_compare
#print axioms optical_strict
#print axioms actual_null_time
end AdS5CFT4.Gauge.SphericalOptical
