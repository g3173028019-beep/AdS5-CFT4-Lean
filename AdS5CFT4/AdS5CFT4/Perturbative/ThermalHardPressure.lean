import AdS5CFT4.Perturbative.ThermalHardQuartic
import AdS5CFT4.Perturbative.ThermalHardFermion
import AdS5CFT4.Perturbative.ThermalHardRouting
import AdS5CFT4.Perturbative.ThermalHardMatsubara

/-! The D=10→d=4 strict hard two-loop vacuum contribution
of N=4 SYM (Andersen et al. 2111.12160, Fig.1 and Eq.16–19).
The previous leaves independently derive the actual finite
color/Lorentz/Wick and Euclidean MW spin contractions,
momentum numerator cancellation, real integer/continuous
routing, and vacuum-subtracted thermal tadpoles.

Physical graph prescription: g²/4 quartic action; negative
connected cubic graph with factor 1/12 (two identical
3-leg vertices and their six bijections); ghost graph
+1/2 times P·Q and one oriented closed MW loop +1/2 times
the measured effective MW spin numerator (includes the
Majorana half). The signs refer to the orientation R=P−Q
of the mixed graph and Euclidean free energy, not to a
new interaction. For massless dimensionally reduced strict
hard sum-integrals, the DR prescription discards scaleless
vacuum tadpoles and preserves loop-momentum shifts. These
are explicitly physical renormalization inputs; the raw
divergent three-propagator sum-integral is never replaced
by a totalized improper value. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalHard
open Real Matrix Finset
open AdS5CFT4.Perturbative.QuarticAdjoint
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def colorFactor(B:TraceBasis N ι):ℂ:=∑b:ι,∑c:ι,∑a:ι,(structConst B a b c)^2

def mwSquare(P:E10→ℂ):ℂ:=∑i,P i*P i
def mwProp(P:E10→ℂ):ℂ:=(mwSquare P)⁻¹

theorem actual_fermion_cancel(P Q:E10→ℂ)
    (A:mwSquare P≠0)(B:mwSquare Q≠0)(C:mwSquare (P-Q)≠0):
    (∑k:E10,mwTrace (euGamma k*slash P*euGamma k*slash Q))*
        mwProp P*mwProp Q*mwProp (P-Q)=
      -32*(mwProp P*mwProp (P-Q)+mwProp Q*mwProp (P-Q)-mwProp P*mwProp Q):=by
  rw [full_fermion_numerator]
  have E(i:E10):2*(P i*Q i)=P i*P i+Q i*Q i-((P-Q) i)*((P-Q) i):=by
    simp only [Pi.sub_apply];ring
  have H:2*(∑i:E10,P i*Q i)=mwSquare P+mwSquare Q-mwSquare (P-Q):=by
    have F:=congrArg (fun X:E10→ℂ=>∑i:E10,X i) (funext E)
    simpa only [mwSquare,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] using F
  unfold mwProp
  field_simp [A,B,C]
  linear_combination -32*H

/-- Factorized cubic graph after actual cubic_cancel and the
three Bose/Bose routed products. -/
def cubicGraph(B:TraceBasis N ι)(b:ℂ):ℂ:=
  -colorFactor B/12*(3*((10:ℂ)-1)*(b*b+b*b+b*b))
/-- The actual derivative ghost numerator is P·Q; its
crossed_numerator_cancel leaves the three signed bosonic
routed products. Symmetry/closed ghost sign as prescribed above. -/
def ghostGraph(B:TraceBasis N ι)(b:ℂ):ℂ:=
  colorFactor B/2*((b*b+b*b-b*b)/2)
/-- In actual_fermion_cancel P and Q are both antiperiodic,
R=P−Q periodic. Positive terms pair one fermion and one
boson; the last pairs two fermionic tadpoles. -/
def fermionGraph(B:TraceBasis N ι)(b f:ℂ):ℂ:=
  colorFactor B/2*(-32*(f*b+f*b-f*f))

def hardTwoLoop(B:TraceBasis N ι)(g2:ℂ)(T:ℝ):ℂ:=
  g2*(quarticGraph 10 B (b1 T)+cubicGraph B (b1 T)+
    ghostGraph B (b1 T)+fermionGraph B (b1 T) (f1 T))

theorem measured_hard_coefficient(h:0<N)(B:TraceBasis N ι)(g2:ℂ){T:ℝ}(HT:0<T):
    hardTwoLoop B g2 T=g2*(N:ℂ)*((N:ℂ)^2-1)*(T:ℂ)^4/4:=by
  obtain ⟨J,K⟩:=true_tadpoles HT
  unfold hardTwoLoop
  rw [physical_quartic h B,J,K]
  unfold cubicGraph ghostGraph fermionGraph colorFactor
  rw [measured_color_factor h B]
  push_cast
  ring

/-- Compare directly to the independently constructed
free-gas energy/pressure (massless pressure = energy/3)
rather than a predicted entropy prefactor. -/
def hardPlusFree(B:TraceBasis N ι)(g2:ℂ)(T:ℝ):ℂ:=
  -(AdS5CFT4.Moduli.Black.Gas.freeEnergyDensity ((N:ℝ)^2-1) T:ℂ)/3+hardTwoLoop B g2 T

theorem relative_hard_free(h:1<N)(B:TraceBasis N ι)(g2:ℂ){T:ℝ}(HT:0<T):
    hardPlusFree B g2 T=
      -((N:ℂ)^2-1)*(π:ℂ)^2*(T:ℂ)^4/6*(1-3*(g2*N)/(2*(π:ℂ)^2)):=by
  rw [hardPlusFree,AdS5CFT4.Moduli.Black.Gas.free_density HT,measured_hard_coefficient (by omega) B g2 HT]
  have E:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  push_cast
  field_simp [E]
  <;>ring

#print axioms actual_fermion_cancel
#print axioms measured_hard_coefficient
#print axioms relative_hard_free
end AdS5CFT4.Perturbative.ThermalHard
