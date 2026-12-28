import AdS5CFT4.SUSY.FermionDilatationTrace
import AdS5CFT4.SUSY.FermionDilatationSource
import AdS5CFT4.Protected.FermionAdjointCenter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Exact finite-color one-loop nonprotected single-fermion tower.
The gauge-invariant odd traces are actual exterior color words;
those that survive finite rank are D2 eigenvectors with no
planarity approximation. The cubic is independently nonzero
for every N≥2 from the measured all-color Wick norm. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
theorem odd_trace_spectrum{N:ℕ}(hN:0<N)(m:ℕ):
 H N (traceWord N (2*(m+1)+1))=
 (2*(2*(m+1)+1:ℕ):ℂ) • traceWord N (2*(m+1)+1):=by
 simpa only [Nat.cast_mul,Nat.cast_ofNat] using
  all_traceless_singlets hN _ (trace_gauge N _) (trace_center N m) (trace_count N _)
theorem cubic_spectrum{N:ℕ}(hN:0<N):H N (traceWord N 3)=(6:ℂ) • traceWord N 3:=by
 have E:=odd_trace_spectrum hN 0
 norm_num at E
 exact E
theorem cubic_nonzero{N:ℕ}(hN:1<N):traceWord N 3≠0:=by
 intro H
 have E:=true_unit_entry_cubic_norm N
 rw [H,map_zero] at E
 have P:0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
 have Q:1<(N:ℝ) := by exact_mod_cast hN
 have K:0<3*(N:ℝ)*((N:ℝ)^2-1):=mul_pos (by positivity) (by nlinarith)
 have B:(3*(N:ℂ)*((N:ℂ)^2-1))≠0:=by exact_mod_cast K.ne'
 exact (smul_ne_zero B one_ne_zero) E.symm
theorem centered_cubic_spectrum{N:ℕ}(hN:0<N):
 H N (Matrix.trace (centered N^3))=(6:ℂ) • Matrix.trace (centered N^3):=by
 rw [true_center_independent_cubic,cubic_spectrum hN]
/-- Source perturbation D=D₀+lamH/(8π²)+… on an actual dimension
9/2 cubic. This is the one-loop value read from the measured
nonzero source state; no claim beyond this order. -/
def oneLoopDimension(lam:ℝ):ℝ:=9/2+6*lam/(8*Real.pi^2)
theorem cubic_first_shift(lam:ℝ):oneLoopDimension lam-9/2=3*lam/(4*Real.pi^2):=by
 unfold oneLoopDimension;ring
#print axioms odd_trace_spectrum
#print axioms cubic_nonzero
#print axioms centered_cubic_spectrum
#print axioms cubic_first_shift
end AdS5CFT4.SUSY.FermionD2
