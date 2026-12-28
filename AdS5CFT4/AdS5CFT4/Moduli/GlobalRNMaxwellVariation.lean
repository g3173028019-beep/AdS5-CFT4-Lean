import AdS5CFT4.Moduli.GlobalRNCanonicalAction
/-! Real radial variation of the imaginary Euclidean electric action.
At the physical solution r³φ′=2a, so the full radial first variation
is a boundary variation. Holding the measured charge fixed makes
the independently evaluated Neumann term cancel exactly, justifying
its sign without appeal to an imposed thermodynamic Legendre relation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Filter Set MeasureTheory
open scoped Interval Topology

def electricAction(G β H c:ℝ)(E:ℝ→ℝ):ℝ:=
    -(β*(2*Real.pi^2))/(32*Real.pi*G)*(∫r in H..c,r^3*(E r)^2)

theorem actual_radial_Gauss {a r:ℝ}(rp:0<r):
    r^3*Charge.fluxE a r=2*a:=by unfold Charge.fluxE;field_simp [rp.ne']

theorem true_electric_variation {G β H c a:ℝ}(Gp:0<G)(Hp:0<H)(hc:H<c)
    {ψ d:ℝ→ℝ}(dc:ContinuousOn d (Icc H c))
    (D:∀r∈Icc H c,HasDerivAt ψ (d r) r):
    HasDerivAt (fun ε=>electricAction G β H c (fun r=>Charge.fluxE a r+ε*d r))
      (-β*chargeCanonical G a*(ψ c-ψ H)) 0:=by
  let B:ℝ→ℝ:=fun r=>r^3*(Charge.fluxE a r)^2
  let C:ℝ→ℝ:=fun r=>r^3*Charge.fluxE a r*d r
  let S:ℝ→ℝ:=fun r=>r^3*(d r)^2
  have Ec:ContinuousOn (Charge.fluxE a) (Icc H c):=by
    unfold Charge.fluxE
    have c:Continuous (fun r:ℝ=>r^3):=by fun_prop
    exact (continuous_const (y:=2*a)).continuousOn.div c.continuousOn (fun r hr=>pow_ne_zero _ (Hp.trans_le hr.1).ne')
  have cR:ContinuousOn (fun r:ℝ=>r^3) (Icc H c):=(by fun_prop : Continuous (fun r:ℝ=>r^3)).continuousOn
  have Bi:IntervalIntegrable B volume H c:=(cR.mul (Ec.pow 2)).intervalIntegrable_of_Icc hc.le
  have Ci:IntervalIntegrable C volume H c:=((cR.mul Ec).mul dc).intervalIntegrable_of_Icc hc.le
  have Si:IntervalIntegrable S volume H c:=(cR.mul (dc.pow 2)).intervalIntegrable_of_Icc hc.le
  have Cross:(∫r in H..c,C r)=2*a*(ψ c-ψ H):=by
    have E:(∫r in H..c,C r)=(∫r in H..c,2*a*d r):=by
      apply intervalIntegral.integral_congr
      intro r hr;rw [uIcc_of_le hc.le] at hr
      unfold C
      rw [actual_radial_Gauss (Hp.trans_le hr.1)]
    rw [E,intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr=>D r (by simpa only [uIcc_of_le hc.le] using hr)) (dc.intervalIntegrable_of_Icc hc.le)]
  let k:ℝ:= -(β*(2*Real.pi^2))/(32*Real.pi*G)
  have F:(fun ε=>electricAction G β H c (fun r=>Charge.fluxE a r+ε*d r))=
      (fun ε=>k*((∫r in H..c,B r)+2*ε*(∫r in H..c,C r)+ε^2*(∫r in H..c,S r))):=by
    funext ε
    unfold electricAction
    change k*(∫r in H..c,r^3*(Charge.fluxE a r+ε*d r)^2)=_
    have E:(∫r in H..c,r^3*(Charge.fluxE a r+ε*d r)^2)=
        (∫r in H..c,(B r+2*ε*C r)+ε^2*S r):=by
      apply intervalIntegral.integral_congr
      intro r _
      unfold B C S;ring
    rw [E,intervalIntegral.integral_add (Bi.add (Ci.const_mul _)) (Si.const_mul _),
        intervalIntegral.integral_add Bi (Ci.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
  rw [F]
  have J:=((hasDerivAt_const (0:ℝ) (∫r in H..c,B r)).add
    (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (∫r in H..c,C r))).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (∫r in H..c,S r))
  apply (J.const_mul k).congr_deriv
  simp only [id_eq,Pi.pow_apply]
  norm_num
  rw [Cross]
  unfold k chargeCanonical
  field_simp [Gp.ne',pi_ne_zero] <;>ring

/-- The actual original Maxwell Dirichlet variation is the measured
flux times the boundary potential variation; the fixed-charge
Neumann boundary term cancels for a smooth gauge variation vanishing
at the bolt. This is a genuine selected radial variational identity. -/
theorem fixed_charge_stationary {G β H c a:ℝ}(Gp:0<G)(Hp:0<H)(hc:H<c)
    {ψ d:ℝ→ℝ}(dc:ContinuousOn d (Icc H c))
    (D:∀r∈Icc H c,HasDerivAt ψ (d r) r)(regular:ψ H=0):
    HasDerivAt (fun ε=>electricAction G β H c (fun r=>Charge.fluxE a r+ε*d r)+
       β*chargeCanonical G a*(Charge.phi H a c+ε*ψ c)) 0 0:=by
  have J:=(true_electric_variation (β:=β) (a:=a) Gp Hp hc dc D).add
    ((((hasDerivAt_id (0:ℝ)).mul_const (ψ c)).const_add (Charge.phi H a c)).const_mul (β*chargeCanonical G a))
  apply J.congr_deriv
  rw [regular]
  ring

#print axioms actual_radial_Gauss
#print axioms true_electric_variation
#print axioms fixed_charge_stationary
end AdS5CFT4.Moduli.Global.RN
