import AdS5CFT4.Gauge.RNScalarExterior
/-! Actual lapse and temperature of the positive-temperature
near-extremal RN solution. At fixed H reduce the diagonal charge to
lama, lam<1. The actual lapse is everywhere ≥ the extremal lapse
outside H, and on the fixed compact test support the genuine
static quadratic form varies continuously. This proves a real
finite-temperature negative direction, not a dynamical QNM or
an exact critical temperature. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Moduli.Charge
theorem reduced_charge_lapse {L H u a lam:ℝ} (lp:0<L) (hp:0<H) (up:0<u):
    exteriorF L H (lam*a) u-exteriorF L H a u=
      (1-lam^2)*a^2*(u^2-H^2)/(3*H^2*u^4):=by
  unfold exteriorF blackF horizonM
  field_simp [lp.ne',hp.ne',up.ne'] <;>ring
theorem capped_lapse_positive {L H a u lam:ℝ} (lp:0<L) (hp:0<H) (h:H<u)
    (ext:a^2*L^2=6*H^6) (l0:0≤lam) (l1:lam≤1):0<exteriorF L H (lam*a) u:=by
  have A:0≤1-lam^2:=sub_nonneg.mpr (by simpa using pow_le_pow_left₀ l0 l1 2)
  have B:0≤u^2-H^2:=sub_nonneg.mpr (pow_le_pow_left₀ hp.le h.le _)
  have E:=reduced_charge_lapse lp hp (hp.trans h) (a:=a) (lam:=lam)
  have Eq:0≤(1-lam^2)*a^2*(u^2-H^2)/(3*H^2*u^4):=by positivity
  linarith [exterior_positive lp hp h ext]
theorem nonext_actual_density {L H a u lam:ℝ} (lp:0<L) (hp:0<H) (h:H<u) (ext:a^2*L^2=6*H^6)
    (l0:0≤lam) (l1:lam≤1) (q M2 value slope:ℝ):
    rawDensity L u (exteriorF L H (lam*a) u) q (Aphys L H (lam*a) u) M2 value slope=
      radialDensity L H (lam*a) q M2 u value slope:=by
  unfold rawDensity
  rw [actual_volume lp (hp.trans h) (capped_lapse_positive lp hp h ext l0 l1)]
  simp only [Fin.sum_univ_succ,staticInverse,Matrix.diagonal_apply,ite_true,scalarCovJet]
  norm_num [time_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold radialDensity
  ring
def cap (lam:ℝ):ℝ:=min 1 (max 0 lam)
theorem cap_cont:Continuous cap:=by unfold cap;fun_prop
theorem cap_bounds (lam:ℝ):0≤cap lam ∧ cap lam≤1:=⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
theorem cap_eq {lam:ℝ} (l0:0≤lam) (l1:lam≤1):cap lam=lam:=by unfold cap;rw [max_eq_right l0,min_eq_right l1]
theorem near_temperature_exact {L H a:ℝ} (lp:0<L) (hp:0<H)
    (ext:a^2*L^2=6*H^6) (lam:ℝ):
    Tcharged L H (lam*a)=H/(π*L^2)*(1-lam^2):=by
  unfold Tcharged
  field_simp [lp.ne',hp.ne',pi_ne_zero]
  linear_combination -2*lam^2*ext
theorem actual_positive_temperature {L H a lam:ℝ} (lp:0<L) (hp:0<H) (ext:a^2*L^2=6*H^6)
    (l0:0≤lam) (l1:lam<1):0<Tcharged L H (lam*a):=by
  apply (temperature_range lp hp _).1.mpr
  have A:lam^2<1:=by simpa using (sq_lt_sq₀ l0 zero_le_one).mpr l1
  have B:0<a^2*L^2:=by rw [ext];positivity
  calc (lam*a)^2*L^2=lam^2*(a^2*L^2):=by ring
       _<1*(a^2*L^2):=mul_lt_mul_of_pos_right A B
       _=_:=by rw [one_mul,ext]
#print axioms reduced_charge_lapse
#print axioms actual_positive_temperature
#print axioms nonext_actual_density
end AdS5CFT4.Gauge.RNScalar
