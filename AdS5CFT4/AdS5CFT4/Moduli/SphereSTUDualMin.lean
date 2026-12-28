import AdS5CFT4.Moduli.SphereSTUDualFixedJUV
/-! Rigorous finite-radius negative energy minimum in the selected
static radial probe potential, for sufficiently large *fixed*
angular momentum when χ>1. It is a statement about a minimum of
one reduced potential (not linear stability for every D3 mode,
an actual nucleation rate, or the regime of validity of
arbitrarily large probe charge at finite N). -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUDualProbe
open Real SphereSTUOne Set Filter
open scoped Topology

def ES(q h p r:ℝ):ℝ:=reducedEnergy 1 q h r 0 p

theorem horizon_energy{q h:ℝ}(qp:0≤q)(hp:0<h)(p:ℝ):ES q h p h=0:=by
  unfold ES
  rw [static_energy_formula,horizon_zero one_pos hp,zero_div,sqrt_zero,zero_mul,regular_time_gauge]
  simp [gauge,horizon_gauge]

theorem energy_continuous{q h r:ℝ}(qp:0≤q)(rp:0<r)(p:ℝ):ContinuousAt (ES q h p) r:=by
  rw [show ES q h p=(fun z=>sqrt (f 1 (mAt 1 q h) q z/H q z)*massEff 1 q h z p-Ct 1 h z-
     (p-shift 1 q h)*gauge 1 q h z) by funext z;exact static_energy_formula 1 q h z p]
  unfold massEff B Ct gauge phi reciprocal
  have Hc:ContinuousAt (H q) r:=(H_jet q rp).continuousAt
  have Fc:ContinuousAt (f 1 (mAt 1 q h) q) r:=(f_jet 1 (mAt 1 q h) q rp).continuousAt
  have Hn:0<H q r:=H_pos qp rp
  have Dn:0<r^2+q:=denom_pos qp rp
  fun_prop (disch := first | positivity | exact Hn.ne' | exact Dn.ne')
  
theorem positive_fixed_tail{q h:ℝ}(qp:0≤q)(hp:0<h)(p:ℝ):
    ∀ᶠ r:ℝ in atTop,0<ES q h p r:=by
  have E:=fixed_static_UV qp hp p
  filter_upwards [E.eventually_const_lt (show (0:ℝ)<1/2 by norm_num),eventually_gt_atTop h] with r hr R
  exact (div_pos_iff_of_pos_right (pow_pos (hp.trans R) 2)).mp hr

theorem finite_min_of_negative{q h p r:ℝ}(qp:0≤q)(hp:0<h)(hr:h<r)(neg:ES q h p r<0):
    ∃ z:ℝ,h<z ∧ ES q h p z<0 ∧ ∀ s>h,ES q h p z≤ES q h p s:=by
  obtain ⟨R,H⟩:=eventually_atTop.mp (positive_fixed_tail qp hp p)
  let b:=max R (r+1)
  have rb:r<b:=lt_of_lt_of_le (lt_add_one r) (le_max_right _ _)
  have hb:=hr.trans rb
  have B0:0<ES q h p b:=H b (le_max_left _ _)
  have C:ContinuousOn (ES q h p) (Icc h b):=fun x hx=>
    (energy_continuous qp (hp.trans_le hx.1) p).continuousWithinAt
  obtain ⟨z,zmem,Hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) C
  have Z:ES q h p z<0:=lt_of_le_of_lt (Hmin ⟨hr.le,rb.le⟩) neg
  have zh:h<z:=by
    by_contra E
    have J:z=h:=le_antisymm (le_of_not_gt E) zmem.1
    rw [J,horizon_energy qp hp] at Z
    exact (lt_irrefl _ Z)
  refine ⟨z,zh,Z,?_⟩
  intro s sh
  by_cases S:s≤b
  · exact Hmin ⟨sh.le,S⟩
  · exact Z.le.trans (H s ((le_max_left _ _).trans (le_of_not_ge S))).le

theorem sufficiently_large_J_minimum{q h:ℝ}(qp:1<q)(hp:0<h):
    ∃ P:ℝ,∀ p>P,∃ z:ℝ,h<z ∧ ES q h p z<0 ∧ ∀ s>h,ES q h p z≤ES q h p s:=by
  have Q:0≤q:=by linarith
  obtain ⟨R,H⟩:=eventually_atTop.mp (tendsto_atBot.mp (probe_runaway qp hp) (-1))
  let R0:=max R (h+1)
  have Rpos:0<R0:=lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨shift 1 q h+R0^2,?_⟩
  intro p P
  let r:=sqrt (p-shift 1 q h)
  have E:0<p-shift 1 q h:=by nlinarith only [P,sq_nonneg R0]
  have sq:r^2=p-shift 1 q h:=sq_sqrt E.le
  have Rr:R0<r:=by
    by_contra N
    have le:r≤R0:=le_of_not_gt N
    have sqle:r^2≤R0^2:=pow_le_pow_left₀ (sqrt_nonneg _) le 2
    linarith
  have hR:h<R0:=lt_of_lt_of_le (lt_add_one h) (le_max_right _ _)
  have Hr:h<r:=hR.trans Rr
  have J:trialCharge q h r=p:=by unfold trialCharge;rw [sq];ring
  have V:trialEnergy q h r≤ -1:=H r ((le_max_left _ _).trans Rr.le)
  have VN:ES q h p r<0:=by
    unfold trialEnergy at V
    rw [J] at V
    exact lt_of_le_of_lt V (by norm_num)
  exact finite_min_of_negative Q hp Hr VN

#print axioms horizon_energy
#print axioms finite_min_of_negative
#print axioms sufficiently_large_J_minimum
end AdS5CFT4.Moduli.SphereSTUDualProbe
