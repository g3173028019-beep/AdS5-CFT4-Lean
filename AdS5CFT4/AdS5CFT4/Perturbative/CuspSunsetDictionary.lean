import AdS5CFT4.Perturbative.CuspSunsetIntegral

/-! Strong cusp at two worldsheet loops: use the *external*
gauge-fixed GS diagram reductions of Roiban–Tseytlin
arXiv:0709.0681 Eq.(3.8)–(3.14), with their common regulator
for the logarithmic products and scaleless power subtraction.
The two master integrals are the independently checked
actual finite 4-dimensional double-momentum integrals.
No derivation of the full cubic/quartic GS ghost action is
claimed; no numerical Catalan value or final coefficient
is used as an input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspSunset
open Real Filter
open scoped Topology

def A3B(D:ℝ):ℝ:=12*D-24*sunset 2
def A4B(D:ℝ):ℝ:=8*D
def A3F:ℝ:= -32*sunset 1
def A4F:ℝ:=0

def gammaB(T D:ℝ):ℝ:=4*π/T*(-A3B D/12+A4B D/8)
def gammaF(T:ℝ):ℝ:=4*π/T*(A3F/16+A4F/8)
def cuspCorrection(T D:ℝ):ℝ:=2*(gammaB T D+gammaF T)

theorem exact_boson_cancellation(T D:ℝ):
    gammaB T D=(4*π/T)*2*sunset 2:=by unfold gammaB A3B A4B;ring

theorem exact_fermion_weight(T:ℝ):gammaF T= -(4*π/T)*2*sunset 1:=by
  unfold gammaF A3F A4F;ring

theorem actual_two_loop_cusp {T:ℝ}(P:0< T)(D:ℝ):
    gammaB T D=catalan/(2*π*T) ∧ gammaF T= -catalan/(π*T) ∧
      cuspCorrection T D= -catalan/(π*T):=by
  rw [cuspCorrection,exact_boson_cancellation,exact_fermion_weight,cusp_masters.1,cusp_masters.2]
  refine ⟨?_,?_,?_⟩ <;>field_simp [pi_ne_zero,P.ne'] <;>ring

theorem a2_readout {T:ℝ}(P:0< T)(D:ℝ):
    π*T*cuspCorrection T D= -catalan:=by
  rw [(actual_two_loop_cusp P D).2.2]
  field_simp [pi_ne_zero,P.ne']
  <;>ring

#print axioms exact_boson_cancellation
#print axioms actual_two_loop_cusp
#print axioms a2_readout
end AdS5CFT4.Perturbative.CuspSunset
