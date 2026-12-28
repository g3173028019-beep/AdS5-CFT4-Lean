import AdS5CFT4.Moduli.GlobalRNAretakisKKFrame
/-! True selected ten-dimensional neutral minimal-scalar separation,
followed by the tuned massive horizon conservation. The original
equal-R Hopf lift and normal-curve realization of the scalar Hessian
are retained, not a free mass assigned to a charge multiplet. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN.Aretakis
open EqualR EqualR.HopfWave
open scoped BigOperators Topology

/-- Local geometric input for the selected IIB scalar: its actual
normal geodesic jets along the explicit regular exterior frame, and
the physical ten-dimensional wave equation on the equal-R Hopf lift.
The coefficient is real; multiplying by a complex angular harmonic
is a convenient complexification of the real linear equation.
No assertion that all normal curves or global PDE solutions exist. -/
structure NeutralData (L H a c:ℝ)(hc:2*c^2=1)(n:ℕ)(U:ScalarJet) where
  D : ℝ→ℝ→ExternalCurves
  E : ℝ→ℝ→ℝ
  grad : ℝ→ℝ→Ten→ℂ
  fieldValue : ∀ t s,(D t s).value=(U.u t s:ℂ)
  normalSecond : ∀ t s i,0<s → (D t s).ψ'' i 0=(frameHessian L H a U.u t s i:ℂ)
  tenEquation : ∀ t s,0<s →
    tenScalarNormal L (E t s) (mixed n n) (mixedPoint c) (mixed_point_unit hc)
      (mixedFrame c hc) (D t s) (grad t s)=0

theorem genuine_neutral_KK {L H a c:ℝ}{hc:2*c^2=1}{n:ℕ}{U:ScalarJet}
    (B:NeutralData L H a c hc n U):
    solvesMassive L H a (KKmassSq L (n+n)) U:=by
  intro t s sp
  have N: D5Normal 0 (B.D t s)=(physicalWave L H a U.u t s:ℂ):=by
    unfold D5Normal qCanonical
    simp only [zero_div,Complex.ofReal_zero,mul_zero,zero_mul,zero_pow (by decide:2≠0),sub_zero,
      B.normalSecond t s _ sp,←Complex.ofReal_mul,←Complex.ofReal_sum]
    congr 1
    exact actual_hessian_trace L H a U.u t sp
  have h:=(neutral_separation L (B.E t s) c hc n (B.D t s) (B.grad t s)).mp
    (B.tenEquation t s sp)
  rw [N,B.fieldValue,←Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

theorem neutral_kk_tuned_charge {L H a c:ℝ}{hc:2*c^2=1}{n:ℕ}{U:ScalarJet}
    (Lp:0<L)(Hp:0<H)(ex:RN.extreme L H a)(B:NeutralData L H a c hc n U)
    (tune:H^2=L^2*8/(((n+n:ℕ):ℝ)*(((n+n:ℕ):ℝ)+4)-24))
    (large:24<((n+n:ℕ):ℝ)*(((n+n:ℕ):ℝ)+4))(t:ℝ):
    secondCharge H U t=secondCharge H U 0:=
  tuned_second_conserved Lp Hp ex (genuine_neutral_KK B)
    ((physical_tuning_radius (k:=((n+n:ℕ):ℝ)) Lp Hp).mpr ⟨large,tune⟩) t

/-- Concrete degree four mode z₁² z̄₂² has true Hopf-neutrality, nonzero
value on the normalized mixed-axis unit point, and k(k+4)=32. At
H=L its second radial charge is exactly conserved. -/
theorem neutral_degree_four_charge {L a c:ℝ}{hc:2*c^2=1}{U:ScalarJet}
    (Lp:0<L)(ex:RN.extreme L L a)(B:NeutralData L L a c hc 2 U)(t:ℝ):
    secondCharge L U t=secondCharge L U 0:=by
  have K:=genuine_neutral_KK B
  have h:KKmassSq L (2+2)=32/L^2:=by norm_num [KKmassSq]
  rw [h] at K
  exact degree_four_at_equal_radius Lp ex K t

#print axioms genuine_neutral_KK
#print axioms neutral_kk_tuned_charge
#print axioms neutral_degree_four_charge
end AdS5CFT4.Moduli.Global.RN.Aretakis
