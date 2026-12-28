import AdS5CFT4.Gauge.STUDCPhysical
/-! Actual mixed radial/spatial Einstein matter source for the three
stationary electrical perturbations. The scalar and trace terms have
no raised/lowered mixed row (stationarity, translational invariance);
the metric-independent Cartan CS term contributes no stress.
The normalized linear electric stress row is precisely −n·E.
A separate geometric Killing constraint gives its vanishing for an
actual stationary solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Moduli.STU

theorem actual_raised_rr(f c x s t a E B ε:ℝ):
    raise f c x s t a E B ε 1 1=0:=by
  obtain ⟨r0,r1,r2,r3,r4⟩:=inverse_row_r f c x s t ε
  simp [raise,field,Fin.sum_univ_succ,r0,r1,r2,r3,r4]
  ring

def mixedStress(f c x s t a E B ε:ℝ):ℝ:=
  ∑j:Ix,raise f c x s t a E B ε 1 j*field a E B ε 2 j
theorem actual_mixedStress(f c x s t a E B ε:ℝ):
    mixedStress f c x s t a E B ε=
      ε*(-a*E/c^2)+ε^3*(t*E+s*B)*E/c^2:=by
  unfold mixedStress
  norm_num [Fin.sum_univ_succ,field,actual_raised_rr,actual_raised_rv]
  ring
theorem actual_mixedStress_jet(f c x s t a E B:ℝ):
    HasDerivAt (mixedStress f c x s t a E B) (-a*E/c^2) 0:=by
  change HasDerivAt (fun ε=>mixedStress f c x s t a E B ε) (-a*E/c^2) 0
  simp_rw [actual_mixedStress f c x s t a E B]
  have Efun:(fun ε:ℝ=>ε*(-a*E/c^2)+ε^3*(t*E+s*B)*E/c^2)=
      fun ε=>ε*(-a*E/c^2)+ε^3*((t*E+s*B)*E/c^2):=by
    funext ε;ring
  rw [Efun]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (-a*E/c^2)).fun_add
    ((hasDerivAt_pow 3 (0:ℝ)).mul_const ((t*E+s*B)*E/c^2)))

def forceRow(Q:Charge)(L G h r s t:ℝ)(E Bd:Fin 3→ℝ)(ε:ℝ):ℝ:=
  ∑i:Fin 3,Kcan G*volume (cEF Q r) (xEF Q L r)*gaugeWeight Q r i*
    mixedStress (fEF Q (horizonM Q h) L r) (cEF Q r) (xEF Q L r) s t
      (ED Q (horizonM Q h) L r i) (L*E i) (Bd i) ε

theorem actual_electric_force_jet {Q:Charge}{L G h r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r)
    (qp:∀i,0≤Q i)(s t:ℝ)(E Bd:Fin 3→ℝ):
    HasDerivAt (forceRow Q L G h r s t E Bd) (-(∑i:Fin 3,boundaryDensity Q L G h i*E i)) 0:=by
  unfold forceRow
  have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>
    (actual_mixedStress_jet (fEF Q (horizonM Q h) L r) (cEF Q r) (xEF Q L r) s t
      (ED Q (horizonM Q h) L r i) (L*E i) (Bd i)).const_mul
      (Kcan G*volume (cEF Q r) (xEF Q L r)*gaugeWeight Q r i))
  apply H.congr_deriv
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←actual_Gauss_match lp hp rp qp i]
  have hc: cEF Q r≠0:=by unfold cEF;positivity [root_pos Q r]
  unfold canCharge volume
  field_simp [hc]

theorem stationary_no_force {Q:Charge}{L G h r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r)
    (qp:∀i,0≤Q i)(s t:ℝ)(E Bd:Fin 3→ℝ)
    (Einstein_radial_constraint:deriv (forceRow Q L G h r s t E Bd) 0=0):
    ∑i:Fin 3,boundaryDensity Q L G h i*E i=0:=by
  rw [(actual_electric_force_jet lp hp rp qp s t E Bd).deriv] at Einstein_radial_constraint
  exact neg_eq_zero.mp Einstein_radial_constraint
#print axioms actual_mixedStress_jet
#print axioms actual_electric_force_jet
#print axioms stationary_no_force
end AdS5CFT4.Gauge.STUDC
