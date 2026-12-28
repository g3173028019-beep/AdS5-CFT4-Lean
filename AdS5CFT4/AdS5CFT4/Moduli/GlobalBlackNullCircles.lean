import AdS5CFT4.Moduli.GlobalBlackNullTrapping

/-! Actual future-null circular solutions with nonzero internal S5
momentum. E=J sqrt(Vnorm) and ell3=J sqrt(kappa) are derived from the
actual normalized action and its conserved quantities, and radial
EL is exactly Vnorm'=0. The sign of the true second derivative is the
radial effective-potential trapping criterion, not all-mode stability
of the ten-dimensional black hole. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalBlackNull
open Real AdS5CFT4.Perturbative.Penrose Causal

def circleEnergy(μ κ J y:ℝ):ℝ:=J*sqrt (potential μ κ y)
def circleT(μ κ J y:ℝ):ℝ:=circleEnergy μ κ J y/lapse μ y
def circlePhi(κ J y:ℝ):ℝ:=J*sqrt κ/y

theorem potential_pos {μ κ y:ℝ}(kp:0≤κ)(yp:0<y)(hp:0<lapse μ y):
    0<potential μ κ y:=mul_pos hp (by positivity)

theorem circle_future {μ κ J y:ℝ}(kp:0≤κ)(Jp:0<J)(yp:0<y)(hp:0<lapse μ y):
    0<circleT μ κ J y:=div_pos (mul_pos Jp (sqrt_pos.2 (potential_pos kp yp hp))) hp

theorem circle_null {μ κ y:ℝ}(kp:0≤κ)(yp:0<y)(hp:0<lapse μ y)(J:ℝ):
    lag μ y (circleT μ κ J y) 0 (circlePhi κ J y) J=0:=by
  unfold lag circleT circleEnergy circlePhi
  simp only [div_pow,mul_pow,Real.sq_sqrt kp,Real.sq_sqrt (potential_pos kp yp hp).le,
    zero_pow (by norm_num:2≠0),zero_div,add_zero]
  unfold potential
  field_simp [yp.ne',hp.ne'] <;>ring

theorem potentialD_expanded (μ κ:ℝ){y:ℝ}(yp:0<y):
    potentialD μ κ y=lapseD μ y*(1+κ/y)-lapse μ y*κ/y^2:=by
  unfold potentialD critPoly lapseD lapse
  field_simp [yp.ne'] <;>ring

theorem true_circular_force {μ κ y:ℝ}(kp:0≤κ)(yp:0<y)(hp:0<lapse μ y)(J:ℝ):
    circularForce μ y (circleT μ κ J y) (circlePhi κ J y)=
      -J^2*potentialD μ κ y/(2*lapse μ y):=by
  unfold circularForce circleT circleEnergy circlePhi
  simp only [div_pow,mul_pow,Real.sq_sqrt kp,Real.sq_sqrt (potential_pos kp yp hp).le]
  rw [potentialD_expanded μ κ yp]
  unfold potential
  field_simp [yp.ne',hp.ne'] <;>ring

/-- The specified constant-radius trajectory with constant temporal and
angular velocities is an original radial EL solution iff the actual
potential derivative vanishes. Every velocity is an actual
derivative of the stated linear coordinate parameter. -/
theorem actual_circle_radial_EL {μ κ J y:ℝ}
    (kp:0≤κ)(Jp:0<J)(yp:0<y)(hp:0<lapse μ y):
    HasDerivAt (fun w ↦ lag μ w (circleT μ κ J y) 0 (circlePhi κ J y) J) 0 y
      ↔ critPoly μ κ y=0 := by
  have D:=circular_radial_jet μ yp.ne' (circleT μ κ J y) (circlePhi κ J y) J
  rw [true_circular_force kp yp hp J] at D
  constructor
  · intro H
    have E:=D.unique H
    have Q:=mul_eq_zero.mp ((div_eq_zero_iff.mp E).resolve_right (mul_pos (by norm_num) hp).ne')
    have V:=Q.resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 Jp.ne'))
    unfold potentialD at V
    exact (div_eq_zero_iff.mp V).resolve_right (pow_ne_zero 3 yp.ne')
  · intro H
    have Z:potentialD μ κ y=0:=by simp [potentialD,H]
    simpa [Z] using D

/-- Genuine radial null allowed-region constraint for arbitrary
velocities with conserved E,ell3,J5. In particular no massive
projection timelike assumption was inserted into the 10d action. -/
theorem true_radial_constraint {μ y:ℝ}(yp:0<y)(hp:0<lapse μ y)
    (dt dy dφ dψ:ℝ)(h:lag μ y dt dy dφ dψ=0):
    dy^2=4*y*((lapse μ y*dt)^2-
      lapse μ y*(dψ^2+(y*dφ)^2/y)):=by
  unfold lag at h
  have H:-(lapse μ y)*dt^2+dy^2/(4*y*lapse μ y)+y*dφ^2+dψ^2=0:=by linarith
  field_simp [yp.ne',hp.ne'] at H ⊢
  linear_combination H

/-- Physical 10d pair null in the actual exterior chart, and the
actual circle angular first variations independently stationary.
The angular constrained EL conditions reduce to the already verified
round great-circle equations. -/
theorem physical_circular_state {μ κ J y L:ℝ}(Lp:0<L)
    (kp:0≤κ)(Jp:0<J)(yp:0<y)(hp:0<lapse μ y)(crit:critPoly μ κ y=0):
    0<circleT μ κ J y ∧
      actualProductPair L μ y (circleT μ κ J y) 0 (circlePhi κ J y) J=0 ∧
      HasDerivAt (fun w ↦ lag μ w (circleT μ κ J y) 0 (circlePhi κ J y) J) 0 y:=by
  refine ⟨circle_future kp Jp yp hp,?_,(actual_circle_radial_EL kp Jp yp hp).mpr crit⟩
  have H:=actual_lag Lp yp hp (circleT μ κ J y) 0 (circlePhi κ J y) J
  rw [circle_null kp yp hp] at H
  exact (div_eq_zero_iff.mp H).resolve_right (by positivity)

/-- Selected two genuinely exterior circular light orbits in the
10d product. Their normalized effective potential has respectively
negative and positive actual second derivative. The second sign
is the stable local radial well of the circular orbit. -/
theorem actual_trapped_circles {μ κ J L:ℝ}(Lp:0<L)(Jp:0<J)(mp:0<μ)(h:μ<κ)
    (D:(κ-μ)^3>27*μ^2*κ^2):
    ∃ u v:ℝ,2*μ<u ∧ u<v ∧
      0<circleT μ κ J u ∧ 0<circleT μ κ J v ∧
      actualProductPair L μ u (circleT μ κ J u) 0 (circlePhi κ J u) J=0 ∧
      actualProductPair L μ v (circleT μ κ J v) 0 (circlePhi κ J v) J=0 ∧
      HasDerivAt (fun w ↦ lag μ w (circleT μ κ J u) 0 (circlePhi κ J u) J) 0 u ∧
      HasDerivAt (fun w ↦ lag μ w (circleT μ κ J v) 0 (circlePhi κ J v) J) 0 v ∧
      (∃ C₁<0,HasDerivAt (potentialD μ κ) C₁ u) ∧
      (∃ C₂>0,HasDerivAt (potentialD μ κ) C₂ v):=by
  obtain ⟨u,v,up,uc,cv,U,V,UE,VE,Uh,Vh,C1,C2,_⟩:=two_critical_points mp h D
  have kp:0≤κ:=(mp.trans h).le
  obtain ⟨Tu,Nu,Eu⟩:=physical_circular_state Lp kp Jp up Uh U
  obtain ⟨Tv,Nv,Ev⟩:=physical_circular_state Lp kp Jp ((middle_pos h).trans cv) Vh V
  exact ⟨u,v,UE,uc.trans cv,Tu,Tv,Nu,Nv,Eu,Ev,
    ⟨_,div_neg_of_neg_of_pos C1 (pow_pos up _),curvature_at_critical μ κ up U⟩,
    ⟨_,div_pos C2 (pow_pos ((middle_pos h).trans cv) _),curvature_at_critical μ κ ((middle_pos h).trans cv) V⟩⟩

#print axioms true_radial_constraint
#print axioms actual_circle_radial_EL
#print axioms actual_trapped_circles
end AdS5CFT4.Moduli.GlobalBlackNull
