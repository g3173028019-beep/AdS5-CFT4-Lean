import AdS5CFT4.Perturbative.GKPFermionTraceMonotone

/-! Exact equality of the two physical periodic fermion discriminants
at all h≥0. In true weighted-flux coordinates the Darboux partner is
a constant swap-and-scale; use actual ODE uniqueness rather than an
assumed supersymmetric determinant cancellation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval
open AdS5CFT4.Perturbative.StringLax.Ordered
set_option backward.isDefEq.respectTransparency false

def partnerSwap(h:ℝ):Op Pair:=sndL.prod (h•fstL)
theorem partnerSwap_read(h:ℝ)(z:Pair):partnerSwap h z=(z.2,h*z.1):=rfl

theorem opposite_sq(p:Modulus)(s x:ℝ):
    (zeroWave p (-s) x)^2=((zeroWave p s x)^2)⁻¹:=by
  field_simp [(zero_wave_pos p s x).ne']
  rw [←mul_pow,mul_comm (zeroWave p (-s) x),opposite_wave_identity,one_pow]

theorem partner_swap_generator(p:Modulus)(s h x:ℝ)(z:Pair):
    partnerSwap h (weightedGen p s h x z)=weightedGen p (-s) h x (partnerSwap h z):=by
  rw [partnerSwap_read,weightedGen_read,weightedGen_read,partnerSwap_read,opposite_sq,inv_inv]
  ext <;>simp <;>ring

theorem actual_partner_transport(p:Modulus)(s h:ℝ)(e:Pair){x:ℝ}(X:0≤x):
    partnerSwap h (T (weightedGen p s h) e x)=
      T (weightedGen p (-s) h) (partnerSwap h e) x:=by
  have D(y:ℝ)(Y:y∈Icc 0 x):HasDerivWithinAt
      (fun z=>partnerSwap h (T (weightedGen p s h) e z))
      (weightedGen p (-s) h y (partnerSwap h (T (weightedGen p s h) e y))) (Icc 0 x) y:=by
    have F:=(partnerSwap h).hasFDerivAt.comp_hasDerivWithinAt y
      (on_interval (weightedGen_cont p s h) X e Y)
    rwa [partner_swap_generator] at F
  have Z:partnerSwap h (T (weightedGen p s h) e 0)=partnerSwap h e:=by rw [at_zero]
  exact (AdS5CFT4.Perturbative.StringLax.Ordered.unique
    (weightedGen_cont p (-s) h) X D Z) ⟨X,le_rfl⟩

theorem weighted_initial_scaling(p:Modulus)(s h a:ℝ)(e:Pair){x:ℝ}(X:0≤x):
    T (weightedGen p s h) (a•e) x=a•T (weightedGen p s h) e x:=by
  have D(y:ℝ)(Y:y∈Icc 0 x):HasDerivWithinAt
      (fun z=>a•T (weightedGen p s h) e z)
      (weightedGen p s h y (a•T (weightedGen p s h) e y)) (Icc 0 x) y:=by
    rw [map_smul]
    exact (on_interval (weightedGen_cont p s h) X e Y).const_smul a
  have Z:a•T (weightedGen p s h) e 0=a•e:=by rw [at_zero]
  exact ((AdS5CFT4.Perturbative.StringLax.Ordered.unique
    (weightedGen_cont p s h) X D Z) ⟨X,le_rfl⟩).symm

theorem actual_partner_equal(p:Modulus){s:ℝ}(S:s^2=1){h:ℝ}(H:0≤h):
    traceRead p s h=traceRead p (-s) h:=by
  rcases H.eq_or_lt with E|P
  · rw [←E,trace_zero,trace_zero]
  have Sm:(-s)^2=1:=by simpa using S
  have X:0≤2*π:=by positivity [pi_pos]
  have A:=actual_partner_transport p s h (1,0) (x:=2*π) X
  have B:=actual_partner_transport p s h (0,1) (x:=2*π) X
  rw [partnerSwap_read,partnerSwap_read] at A B
  have C:((0,h*1):Pair)=h•((0,1):Pair):=by ext <;> simp [smul_eq_mul]
  rw [C] at A
  rw [weighted_initial_scaling p (-s) h h (0,1) X] at A
  have A2:=congrArg Prod.snd A
  change h*(T (weightedGen p s h) (1,0) (2*π)).1=
    h*(T (weightedGen p (-s) h) (0,1) (2*π)).2 at A2
  have A3:=mul_left_cancel₀ P.ne' A2
  have B1:=congrArg Prod.fst B
  change (T (weightedGen p s h) (0,1) (2*π)).2=
    (T (weightedGen p (-s) h) (1,h*0) (2*π)).1 at B1
  rw [mul_zero] at B1
  simp only [trace_actual,actual_weighted_transfer p S,actual_weighted_transfer p Sm]
  rw [A3,B1,add_comm]

#print axioms actual_partner_transport
#print axioms actual_partner_equal
end AdS5CFT4.Perturbative.GKP.Lame
