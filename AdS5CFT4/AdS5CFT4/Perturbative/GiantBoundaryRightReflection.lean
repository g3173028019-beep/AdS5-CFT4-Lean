import AdS5CFT4.Perturbative.GiantBoundaryOriginalOrder

/-! Physical right endpoint is obtained by reflecting the actual
position coordinate j↦L+1−j, not by asserting the same phase as
the left endpoint. Its extra propagation factor is explicit.
The independent two-impurity reflection then follows on the
other slot with reversed rapidities. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantBoundary
open Complex

theorem reflected_wave(x A B:ℂ)(X:x≠0)(L j:ℕ)(J:j≤L+1):
    wave x A B (L+1-j)=wave x (B*x⁻¹^(L+1)) (A*x^(L+1)) j:=by
  unfold wave
  rw [pow_sub₀ x X J,pow_sub₀ (x⁻¹) (inv_ne_zero X) J]
  simp only [inv_pow,inv_inv]
  ring

theorem reflected_left_amplitudes(x A B:ℂ)(X:x≠0)(L:ℕ)(i:Flavor):
    B*x⁻¹^(L+1)=kFactor x i*(A*x^(L+1)) ↔
      A=x⁻¹^(2*(L+1))*kFactor x⁻¹ i*B:=by
  have K:kFactor x i≠0:=by
    intro E
    have T:=reflection_unitary x X i
    rw [E,zero_mul] at T
    norm_num at T
  have Kinv:kFactor x⁻¹ i=(kFactor x i)⁻¹:=by
    calc
      _=(kFactor x⁻¹ i*kFactor x i)*(kFactor x i)⁻¹:=by field_simp [K]
      _=_:=by rw [mul_comm (kFactor x⁻¹ i),reflection_unitary x X i,one_mul]
  rw [show 2*(L+1)=(L+1)*2 by omega,pow_mul,inv_pow,Kinv]
  let w:=x^(L+1)
  have W:w≠0:=pow_ne_zero _ X
  change B*w⁻¹=kFactor x i*(A*w) ↔ A=(w⁻¹)^2*(kFactor x i)⁻¹*B
  constructor <;> intro H <;> field_simp [W,K] at H ⊢ <;> linear_combination -H


theorem mom_neg(u:ℝ):mom (-u)=(mom u)⁻¹:=by
  unfold mom
  rw [inv_div]
  push_cast
  rw [show -(u:ℂ)+I/2= -((u:ℂ)-I/2) by ring,
    show -(u:ℂ)-I/2= -((u:ℂ)+I/2) by ring,neg_div_neg_eq]

def otherSlot(f:PairWave):PairWave:=fun a b=>f b a
theorem other_twice(f:PairWave):otherSlot (otherSlot f)=f:=rfl

theorem other_S(u v:ℝ)(f:PairWave):
    otherSlot (literalS u v f)=literalS u v (otherSlot f):=by
  funext a b
  unfold literalS factorSource gaugeSign tensorR rL rR otherSlot
  ring

def rightK(L:ℕ)(u:ℝ)(f:PairWave):PairWave:=
  scaled ((mom u)⁻¹^(2*(L+1))) (otherSlot (actualK (-u) (otherSlot f)))

theorem literalS_scaled(u v:ℝ)(c:ℂ)(f:PairWave):
    literalS u v (scaled c f)=scaled c (literalS u v f):=by
  rw [literalS_bind,polyS_scaled,literalS_bind,scaled_scaled,scaled_scaled,mul_comm (sScale u v)]

theorem actualK_scaled_input(u:ℝ)(c:ℂ)(f:PairWave):
    actualK u (scaled c f)=scaled c (actualK u f):=by
  funext a b
  unfold actualK scaled
  ring

theorem other_scaled(c:ℂ)(f:PairWave):otherSlot (scaled c f)=scaled c (otherSlot f):=rfl

theorem source_right_order(L:ℕ)(u v:ℝ)(f:PairWave):
    literalS (-u) (-v) (rightK L u (literalS (-u) v (rightK L v f)))=
      rightK L v (literalS (-u) v (rightK L u (literalS (-u) (-v) f))):=by
  unfold rightK
  simp only [literalS_scaled,other_scaled,actualK_scaled_input,scaled_scaled,other_S,other_twice]
  have E:=congrArg otherSlot (source_boundary_Yang_Baxter (-u) (-v) (otherSlot f))
  simp only [other_S,neg_neg] at E
  rw [←other_S] at E
  -- Keep both propagation scalar factors; they commute.
  rw [mul_comm ((mom u)⁻¹^(2*(L+1)))]
  -- Rewriting by otherSlot involutivity transfers the same equation
  -- to the second physical flavor slot.
  exact congrArg (scaled ((mom v)⁻¹^(2*(L+1))*((mom u)⁻¹^(2*(L+1))))) (by
    simpa only [other_S,other_twice,neg_neg] using
      congrArg otherSlot (source_boundary_Yang_Baxter (-u) (-v) (otherSlot f)))

#print axioms reflected_wave
#print axioms reflected_left_amplitudes
#print axioms source_right_order
end AdS5CFT4.Perturbative.GiantBoundary
