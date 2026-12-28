import AdS5CFT4.Moduli.GlobalNullDoubleOrbit
import AdS5CFT4.Moduli.D3NullGreatCircle

/-! The explicitly constructed orbit solves the full constrained
angular EL equations as well as the time/radial equations. Actual S³
and S⁵ points and velocities are retained, not merely cyclic angle
parameters. The original global product metric is null. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalNull
open Real AdS5CFT4.Perturbative.Penrose Causal
open scoped BigOperators

theorem Orbit.actual_radial_coordinate (O:Orbit)(s:ℝ):
    HasDerivAt (fun t ↦ rho (O.y t)) (rhoRate (O.y s) (O.dy s)) s :=
  actual_rho_path (O.y_jet s) (O.yp s)

theorem Orbit.actual_n3 (O:Orbit)(s:ℝ):
    HasDerivAt (fun t ↦ circle3 (O.angle3 t))
      (O.dφ s • circle3V (O.angle3 s) 1) s:=
  (circle3_jet (O.angle3 s)).scomp s (O.angle3_jet s)

theorem Orbit.actual_s5 (B:OrthoPair)(O:Orbit)(s:ℝ):
    HasDerivAt (fun t ↦ (greatCircle B O.j t).val) (circleV B O.j s) s :=
  greatCircle_jet B O.j s

theorem Orbit.original_null (O:Orbit){L:ℝ}(Lp:0<L)(s:ℝ):
    global L (rho (O.y s)) 0
      (motionJet (O.y s) (O.angle3 s) (O.dt s) (O.dy s) (O.dφ s) (O.dψ s))
      (motionJet (O.y s) (O.angle3 s) (O.dt s) (O.dy s) (O.dφ s) (O.dψ s))=0:=by
  have H:=actual_lag (O.yp s) Lp (O.angle3 s) (O.dt s) (O.dy s) (O.dφ s) (O.dψ s)
  rw [O.null_action] at H
  exact (div_eq_zero_iff.mp H).resolve_right (by positivity)

def Orbit.p3(O:Orbit)(s:ℝ):Four:=O.y s • (O.dφ s • circle3V (O.angle3 s) 1)

theorem Orbit.p3_exact(O:Orbit)(s:ℝ):
    O.p3 s=O.J3 • circle3V (O.angle3 s) 1:=by
  unfold Orbit.p3
  rw [smul_smul]
  change spin3 (O.y s) (O.dφ s) • _ = _
  rw [O.true_J3]

theorem d4_smul_real (a:ℝ)(v w:Four):d4 (a • v) w=a*d4 v w:=by
  unfold d4
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _;ring

theorem d4_neg_real(v w:Four):d4 (-v) w= -d4 v w:=by
  rw [←neg_one_smul ℝ v,d4_smul_real]
  ring

/-- Actual conjugate S3 vector derivative is normal to the sphere:
it pairs to zero with every allowed tangent variation. -/
theorem Orbit.actual_s3_EL (O:Orbit)(s:ℝ):
    ∃ V:Four,HasDerivAt O.p3 V s ∧
      ∀ w:Four,d4 (circle3 (O.angle3 s)) w=0 → d4 V w=0:=by
  have H : HasDerivAt (fun t ↦ O.J3 • circle3V (O.angle3 t) 1)
    (O.J3 • (O.dφ s • (-(circle3 (O.angle3 s))))) s:=
    ((circle3_second (O.angle3 s)).scomp s (O.angle3_jet s)).const_smul O.J3
  refine ⟨O.J3 • (O.dφ s • (-(circle3 (O.angle3 s)))),?_,?_⟩
  · have E:O.p3=(fun t ↦ O.J3 • circle3V (O.angle3 t) 1):=funext O.p3_exact
    rwa [E]
  · intro w hw
    rw [d4_smul_real,d4_smul_real,d4_neg_real,hw,neg_zero,mul_zero,mul_zero]

/-- Actual conjugate S5 vector derivative is likewise normal for
the independently measured true round S5. -/
theorem Orbit.actual_s5_EL (B:OrthoPair)(O:Orbit)(s:ℝ):
    HasDerivAt (circleV B O.j) (circleA B O.j s) s ∧
    ∀ w:D3Transverse,sphereTangent (greatCircle B O.j s) w →
      inner ℝ (circleA B O.j s) w=0:=by
  refine ⟨greatCircle_second B O.j s,?_⟩
  intro w hw
  unfold circleA
  rw [real_inner_smul_left,show inner ℝ (greatCircle B O.j s).val w=0 from hw]
  ring

#print axioms Orbit.original_null
#print axioms Orbit.actual_s3_EL
#print axioms Orbit.actual_s5_EL
end AdS5CFT4.Moduli.GlobalNull
