import AdS5CFT4.Gauge.IIBLinearMetricInverse
/-! Actual nonlinear SL(6)/SO(6) scalar/gauge matrix action
(Cvetič et al. hep-th/0003103 eqs. 8–9 is the physical 5d input).
All six indices are retained, over real noncommuting matrices.
The scalar sigma-model -Tr(T⁻¹ DT T⁻¹ DT)/4 and parity-even
gauge kinetic +Tr(T⁻¹ F T⁻¹ F)/8 (two-form component contractions)
share the exact matrix inverse derivative. No commuting T, DT or F
is assumed; no assertion of complete nonlinear 10d consistent uplift.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators
abbrev Mat:=Matrix (Fin 6) (Fin 6) ℝ
open AdS5CFT4.Gauge.IIBLinear (EntryJet actual_inverse_derivative)

def bracket(A B:Mat):Mat:=A*B-B*A
def quadratic(T P:Mat):ℝ:=(T⁻¹*P*T⁻¹*P).trace
def scalarDensity(T P:Mat):ℝ:= -quadratic T P/4
def gaugeDensity(T F:Mat):ℝ:=quadratic T F/8
def potential(g:ℝ)(T:Mat):ℝ:=g^2*((T*T).trace-T.trace^2/2)

theorem productJet {A B:ℝ→Mat}{dA dB:Mat}{t:ℝ}
    (a:EntryJet A dA t)(b:EntryJet B dB t):
    EntryJet (fun y=>A y*B y) (dA*B t+A t*dB) t:=by
  intro i j
  have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(a i k).fun_mul (b k j))
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using J

theorem traceJet {A:ℝ→Mat}{dA:Mat}{t:ℝ}(a:EntryJet A dA t):
    HasDerivAt (fun y=>(A y).trace) dA.trace t:=by
  unfold Matrix.trace Matrix.diag
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>a i i)

theorem affineJet(T H:Mat)(t:ℝ):EntryJet (fun y=>T+y•H) H t:=by
  intro i j
  simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] using
    ((hasDerivAt_id' t).mul_const (H i j)).const_add (T i j)

/-- Algebraic trace derivative of S P S P after the actual inverse
derivative has been supplied. The order of all factors matters. -/
theorem trace_quad_variation(S P H K:Mat):
    ((-S*H*S*P+S*K)*(S*P)+(S*P)*(-S*H*S*P+S*K)).trace=
      -2*(H*S*P*S*P*S).trace+2*(K*S*P*S).trace:=by
  rw [Matrix.trace_add,Matrix.trace_mul_comm (S*P) _]
  have E:(-S*H*S*P+S*K)*(S*P)=
      -(S*(H*S*P*S*P))+S*(K*S*P):=by noncomm_ring
  rw [E,Matrix.trace_add,Matrix.trace_neg,Matrix.trace_mul_comm S (H*S*P*S*P),
    Matrix.trace_mul_comm S (K*S*P)]
  ring

theorem true_quad_variation {T P:ℝ→Mat}{H K:Mat}{t:ℝ}
    (dT:EntryJet T H t)(dP:EntryJet P K t)(hn:(T t).det≠0):
    HasDerivAt (fun y=>quadratic (T y) (P y))
      (-2*(H*(T t)⁻¹*P t*(T t)⁻¹*P t*(T t)⁻¹).trace+
        2*(K*(T t)⁻¹*P t*(T t)⁻¹).trace) t:=by
  let S:=fun y=>(T y)⁻¹
  let U:=fun y=>S y*P y
  let dS:= -(T t)⁻¹*H*(T t)⁻¹
  let dU:=dS*P t+S t*K
  have d:EntryJet S dS t:=actual_inverse_derivative dT hn
  have V:EntryJet U dU t:=productJet d dP
  have J:=traceJet (productJet V V)
  have E:(fun y=>quadratic (T y) (P y))=(fun y=>(U y*U y).trace):=by
    funext y;unfold quadratic U S;rw [Matrix.mul_assoc ((T y)⁻¹*P y) _ _]
  rw [E]
  apply J.congr_deriv
  unfold dU dS U S
  exact trace_quad_variation _ _ _ _

theorem true_scalar_variation {T P:ℝ→Mat}{H K:Mat}{t:ℝ}
    (dT:EntryJet T H t)(dP:EntryJet P K t)(hn:(T t).det≠0):
    HasDerivAt (fun y=>scalarDensity (T y) (P y))
      ((H*(T t)⁻¹*P t*(T t)⁻¹*P t*(T t)⁻¹).trace/2-
        (K*(T t)⁻¹*P t*(T t)⁻¹).trace/2) t:=by
  apply ((true_quad_variation dT dP hn).neg.div_const 4).congr_deriv
  ring

theorem true_gauge_variation {T P:ℝ→Mat}{H K:Mat}{t:ℝ}
    (dT:EntryJet T H t)(dP:EntryJet P K t)(hn:(T t).det≠0):
    HasDerivAt (fun y=>gaugeDensity (T y) (P y))
      (-(H*(T t)⁻¹*P t*(T t)⁻¹*P t*(T t)⁻¹).trace/4+
        (K*(T t)⁻¹*P t*(T t)⁻¹).trace/4) t:=by
  apply ((true_quad_variation dT dP hn).div_const 8).congr_deriv
  ring

theorem true_potential_variation (g:ℝ){T:ℝ→Mat}{H:Mat}{t:ℝ}(dT:EntryJet T H t):
    HasDerivAt (fun y=>potential g (T y))
      (g^2*(H*((2:ℝ)•T t-(T t).trace•(1:Mat))).trace) t:=by
  have A:=traceJet (productJet dT dT)
  have B:=traceJet dT
  unfold potential
  apply ((A.fun_sub ((B.pow 2).div_const 2)).const_mul (g^2)).congr_deriv
  rw [Matrix.trace_add,Matrix.trace_mul_comm (T t) H]
  simp [mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  ring

#print axioms true_quad_variation
#print axioms true_scalar_variation
#print axioms true_gauge_variation
#print axioms true_potential_variation
end AdS5CFT4.Gauge.SO6
