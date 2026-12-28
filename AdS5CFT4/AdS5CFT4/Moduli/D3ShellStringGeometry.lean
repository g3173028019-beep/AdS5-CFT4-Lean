import AdS5CFT4.Moduli.D3UniformShellWave
import AdS5CFT4.Moduli.SpatialCircleStringIntegral

/-! Original static F1 optical metric for the exact continuous uniformly
distributed D3 shell, or the decoupled point stack (R=0 and r>0).
No replacement by the metric of a generic discrete Coulomb vacuum.
The calibration inequality is valid on an actual monotone radial graph
even if it crosses the continuous shell, as the metric is continuous. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.String
open Real Set MeasureTheory
open scoped Interval

def horiz (Q R r:ℝ):ℝ := (max R r)^2/sqrt Q
def opt (Q R r v:ℝ):ℝ := sqrt ((horiz Q R r*v)^2+1)
def deficit (R m r:ℝ):ℝ:=1-(max R m/max R r)^4

theorem max_pos (R:ℝ){r:ℝ}(rp:0<r):0<max R r:=rp.trans_le (le_max_right _ _)

theorem warp_pos_r {Q R r:ℝ}(qp:0<Q)(rp:0<r):0<radialWarp Q R r:=
  div_pos qp (pow_pos (max_pos R rp) _)

theorem horiz_pos {Q R r:ℝ}(qp:0<Q)(rp:0<r):0<horiz Q R r:=
  div_pos (pow_pos (max_pos R rp) _) (sqrt_pos.2 qp)

theorem horiz_sq {Q R r:ℝ}(qp:0<Q)(rp:0<r):
    horiz Q R r ^ 2=(radialWarp Q R r)⁻¹:=by
  unfold horiz radialWarp
  rw [div_pow,sq_sqrt qp.le]
  rw [inv_div]
  ring

theorem physical_point_warp (Q:ℝ){r:ℝ}(rp:0<r):
    radialWarp Q 0 r=Q/r^4:=outside_warp Q 0 r rp.le

theorem actual_graph_speed {Q R r:ℝ}(qp:0<Q)(rp:0<r)
    (e:D3Parallel)(ω:D3Transverse)(he:‖e‖=1)(hw:‖ω‖=1)(v:ℝ):
    stringSpeed (radialWarp Q R ‖r•ω‖) (v•e) ω=opt Q R r v:=by
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos rp,hw,mul_one]
  rw [stringSpeed,induced_negative_det (warp_pos_r qp rp),←horiz_sq qp rp]
  unfold opt
  simp only [hw,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
  congr 1
  ring

theorem actual_graph_jet (e:D3Parallel)(ω:D3Transverse){x:ℝ→ℝ}{v r:ℝ}
    (h:HasDerivAt x v r):
    HasDerivAt (fun u↦x u • e) (v•e) r ∧ HasDerivAt (fun u:ℝ↦u•ω) ω r:=by
  constructor
  · exact h.smul_const e
  · simpa using (hasDerivAt_id r).smul_const ω

theorem actual_horizontal_speed {Q R r:ℝ}(qp:0<Q)(rp:0<r)
    (e:D3Parallel)(he:‖e‖=1)(v:ℝ):
    stringSpeed (radialWarp Q R r) (v•e) 0=horiz Q R r*|v|:=by
  rw [stringSpeed,induced_negative_det (warp_pos_r qp rp),←horiz_sq qp rp]
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,norm_smul,he,mul_one,
    Real.norm_eq_abs]
  rw [←mul_pow,sqrt_sq (mul_nonneg (horiz_pos qp rp).le (abs_nonneg _))]

theorem vertical_exact (Q R r:ℝ):opt Q R r 0=1:=by simp [opt]

theorem horiz_mono {Q R m r:ℝ}(mp:0<m)(mr:m≤r):
    horiz Q R m≤horiz Q R r:=by
  unfold horiz
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (max_pos R mp).le
    (max_le_max le_rfl mr) _) (sqrt_nonneg _)

/-- Cauchy calibration controls both the bottom warp and the UV radial
mass subtraction. The deficit exactly vanishes inside a shell. -/
theorem calibrated {Q R m r v:ℝ}(qp:0<Q)(mp:0<m)(mr:m≤r)(vp:0≤v):
    horiz Q R m*v+deficit R m r≤opt Q R r v:=by
  let a:=horiz Q R r
  let s:=horiz Q R m
  have ap:0<a:=horiz_pos qp (mp.trans_le mr)
  have sp:0<s:=horiz_pos qp mp
  let c:=s/a
  let d:=sqrt (1-c^2)
  have cp:0<c:=div_pos sp ap
  have cl:c≤1:=(div_le_one ap).mpr (horiz_mono mp mr)
  have c2:c^2=(max R m/max R r)^4:=by
    unfold c s a horiz
    field_simp [(sqrt_pos.2 qp).ne',(max_pos R (mp.trans_le mr)).ne'] <;>ring
  have dn:0≤d:=sqrt_nonneg _
  have hds:d^2=1-c^2:=sq_sqrt (sub_nonneg.mpr (pow_le_one₀ cp.le cl))
  have d1:d≤1:=by
    change sqrt (1-c^2)≤1
    exact (sqrt_le_sqrt (sub_le_self _ (sq_nonneg c))).trans_eq sqrt_one
  have dd:deficit R m r≤d:=by
    unfold deficit
    rw [←c2,←hds]
    nlinarith only [mul_nonneg dn (sub_nonneg.mpr d1)]
  have srel:s=a*c:=by unfold c;field_simp [ap.ne']
  have I:(s*v+d)^2+(d*(a*v)-c)^2=(a*v)^2+1:=by
    rw [srel]
    calc
      _=(c^2+d^2)*((a*v)^2+1):=by ring
      _=_:=by rw [show c^2+d^2=1 by linarith,one_mul]
  have cmp:s*v+d≤sqrt ((a*v)^2+1):=by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by positivity)]
    nlinarith only [I,sq_nonneg (d*(a*v)-c)]
  calc
    _ ≤ s*v+d := by linarith
    _ ≤ _ := cmp

#print axioms actual_graph_speed
#print axioms actual_graph_jet
#print axioms actual_horizontal_speed
#print axioms calibrated
end AdS5CFT4.Moduli.UniformShell.String
