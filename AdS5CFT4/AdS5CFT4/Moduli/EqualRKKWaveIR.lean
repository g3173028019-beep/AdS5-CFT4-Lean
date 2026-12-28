import AdS5CFT4.Moduli.EqualRKKWaveOperator
import AdS5CFT4.Moduli.D3IRIndices
/-! In the actual equal-R electric throat, the minimum-coupled
massless ten-dimensional scalar reduces to charged harmonics with
m²L²=k(k+4), q_R=m_Hopf/√3. Every true homogeneous charge
eigenpolynomial satisfies |m_Hopf|≤k, so the independent actual
AdS2 charged indicial equation has strictly positive discriminant.
This is specifically the minimally coupled scalar (e.g. linear
dilaton with constant background and vanishing three-forms), not
the distinct metric/five-form mixed 20′ scalar, and does not assert
global dynamical stability of the exterior charged solution. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR.HopfWave
open AdS5CFT4.Protected MvPolynomial Real Complex Finset
open scoped BigOperators

def KKmassSq(L:ℝ)(k:ℕ):ℝ:=(k:ℝ)*((k:ℝ)+4)/L^2

theorem true_selected_separation (L E q:ℝ)(p:P)(k:ℕ)(hp:p.IsHomogeneous k)
    (harm:KK.Polarization.lap p=0)(eig:chargeOp p=C (q:ℂ)*p)
    (x:V)(hx:dot x x=1)(B:AdaptedHorizontal x)(yn:evalReal p x≠0)
    (D:ExternalCurves)(grad:Ten→ℂ):
    tenScalarNormal L E p x hx B D grad=0 ↔
      D5Normal q D=(KKmassSq L k:ℂ)*D.value:=by
  rw [actual_KK_wave_split L E q p k hp harm eig x hx B D grad,
    mul_eq_zero]
  simp only [yn,or_false,sub_eq_zero]
  unfold KKmassSq
  push_cast
  rfl

theorem actual_IR_BF_lower {L H:ℝ}(lp:0<L)(Hpos:0<H)(p:P)(k:ℕ)
    (hp:p.IsHomogeneous k)(pn:p≠0)(m:ℝ)(eig:chargeOp p=C (m:ℂ)*p)
    (κ:Fin 3→ℝ):
    1/4+(k:ℝ)^2/36+(k:ℝ)/3≤
      Charge.BFdisc L H (qCanonical m) (KKmassSq L k) κ:=by
  have h:=actual_charge_bound k p hp pn m eig
  have sq:m^2≤(k:ℝ)^2:=by
    have e:=mul_nonneg (sub_nonneg.mpr h.2) (by linarith [h.1]:0≤(k:ℝ)+m)
    nlinarith
  have mom:0≤Charge.momentum2 κ:=by unfold Charge.momentum2;positivity
  have w:0≤(L^2/12)*((L/H)^2*Charge.momentum2 κ):=by positivity
  have mass:L^2/12*KKmassSq L k=(k:ℝ)*((k:ℝ)+4)/12:=by
    unfold KKmassSq;field_simp [lp.ne'] <;>ring
  unfold Charge.BFdisc Charge.ellSq Charge.effectiveM2 qCanonical
  rw [show (m/Real.sqrt 3)^2=m^2/3 by rw [div_pow,Real.sq_sqrt (by norm_num:0≤(3:ℝ))],mul_add,mass]
  nlinarith

/-- The real exponents of the independent actual charged AdS2
wave equation exist and are two distinct roots, at every spatial
momentum and in every nonzero harmonic eigenmode. -/
theorem all_minimal_KK_real_roots {L H a:ℝ}(lp:0<L)(Hpos:0<H)
    (ext:a^2*L^2=6*H^6)(p:P)(k:ℕ)(hp:p.IsHomogeneous k)(pn:p≠0)
    (m:ℝ)(eig:chargeOp p=C (m:ℂ)*p)(κ:Fin 3→ℝ):
    let B:=Charge.BFdisc L H (qCanonical m) (KKmassSq L k) κ
    0<B ∧
      Charge.actualPower L H a (qCanonical m) (KKmassSq L k) κ (1/2+Real.sqrt B) ∧
      Charge.actualPower L H a (qCanonical m) (KKmassSq L k) κ (1/2-Real.sqrt B) ∧
      1/2-Real.sqrt B<1/2+Real.sqrt B:=by
  dsimp only
  let B:=Charge.BFdisc L H (qCanonical m) (KKmassSq L k) κ
  have h:0<B:=lt_of_lt_of_le (by positivity) (actual_IR_BF_lower lp Hpos p k hp pn m eig κ)
  have e:=Charge.real_indices lp Hpos ext (qCanonical m) (KKmassSq L k) κ
  refine ⟨h,(e.2 _).mpr ⟨h.le,Or.inl rfl⟩,(e.2 _).mpr ⟨h.le,Or.inr rfl⟩,?_⟩
  linarith [Real.sqrt_pos.2 h]
#print axioms true_selected_separation
#print axioms actual_IR_BF_lower
#print axioms all_minimal_KK_real_roots
end AdS5CFT4.Moduli.EqualR.HopfWave
