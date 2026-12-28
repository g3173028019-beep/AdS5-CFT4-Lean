import AdS5CFT4.Gauge.NonlinearFGTauSource
/-! Four-derivative local axiodilaton anomaly in the original
two-derivative Einstein-sigma truncation. Coefficient equations
below are the necessary tangential and radial FG Einstein
constraints and Jacobi volume equations. The distinct nonlinear
sigma tension and stress follow from the actual target metric.
The radial metric geometry is proved separately; the present
theorem does not assume or produce an all-order bulk filling. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Finset
open AdS5CFT4.Gauge.MarginalFG (J H trace_one_4 trace_schouten)
open AdS5CFT4.Gauge.GravitonCubic (I M)
open scoped BigOperators
def vFourth(h k:M):ℝ:=k.trace/2+h.trace^2/8-(h*h).trace/4
def curvatureSq(S:M):ℝ:=(S*S).trace-S.trace^2/3
def logEnergy(Ric:M)(b dA dB:ℝ)(p q:I→ℝ):ℝ:=
    curvatureSq (effectiveRic Ric b p q)+tensionNorm b dA dB p q/2
theorem actual_effective_second {Ric h:M}{b:ℝ}{p q:I→ℝ}
    (E:Ric+(2:ℝ)•h+h.trace•(1:M)=(1/2:ℝ)•sourceStress b p q):h=H (effectiveRic Ric b p q):=by
  apply AdS5CFT4.Gauge.MarginalFG.actual_Einstein_second
  unfold effectiveRic
  rw [sub_add_eq_add_sub,sub_add_eq_add_sub,E,sub_self]
theorem trace_H(S:M):(H S).trace= -S.trace/6:=by
  unfold H
  rw [Matrix.trace_neg,trace_schouten]
  unfold J;ring
theorem trace_Hsq(S:M):((H S)*(H S)).trace=(S*S).trace/4-S.trace^2/18:=by
  unfold H AdS5CFT4.Gauge.MarginalFG.schouten
  simp only [neg_mul_neg,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sub_mul,mul_sub,one_mul,mul_one,
    Matrix.trace_sub,Matrix.trace_smul,trace_one_4,smul_eq_mul]
  ring
theorem actual_v4_trace {Ric h k:M}{b dA dB a2 b2:ℝ}{p q:I→ℝ}
    (bp:0<b)
    (E:Ric+(2:ℝ)•h+h.trace•(1:M)=(1/2:ℝ)•sourceStress b p q)
    (R: -4*k.trace+(h*h).trace=2*(a2^2+b2^2)/b^2)
    (Ea:-4*a2+tensionA b dA p q=0)(Eb:-4*b2+tensionB b dB p q=0):
    vFourth h k= -logEnergy Ric b dA dB p q/32:=by
  have h0:=actual_effective_second E
  have T:=(actual_leading_sigma p q Ea Eb)
  have R0:k.trace=(h*h).trace/4-(a2^2+b2^2)/(2*b^2):=by linear_combination (-1/4)*R
  unfold vFourth logEnergy curvatureSq tensionNorm
  rw [R0,h0,trace_H,trace_Hsq,T.1,T.2]
  ring
/-- The trace of the original five-dimensional Einstein equation
is R_bulk+20/L² = ½ sigmaNorm. Hence the bare on-shell bulk
Lagrangian R_bulk+12/L²−½ sigmaNorm is exactly −8/L²,
including the genuinely nonlinear scalar gradients. -/
theorem actual_on_shell_trace {L Rbulk sigmaNorm:ℝ}(Lp:0<L)
    (E:Rbulk+20/L^2=sigmaNorm/2):
    Rbulk+12/L^2-sigmaNorm/2= -8/L^2:=by linear_combination E
theorem actual_log_response {L G b dA dB a2 b2:ℝ}{Ric h k:M}{p q:I→ℝ}
    (Lp:0<L)(gp:0<G)(bp:0<b)
    (E:Ric+(2:ℝ)•h+h.trace•(1:M)=(1/2:ℝ)•sourceStress b p q)
    (R: -4*k.trace+(h*h).trace=2*(a2^2+b2^2)/b^2)
    (Ea:-4*a2+tensionA b dA p q=0)(Eb:-4*b2+tensionB b dB p q=0):
    -L^3/(2*π*G)*vFourth h k=L^3/(64*π*G)*logEnergy Ric b dA dB p q:=by
  rw [actual_v4_trace bp E R Ea Eb];ring
#print axioms actual_effective_second
#print axioms actual_v4_trace
#print axioms actual_log_response
end AdS5CFT4.Gauge.NonlinearFG
