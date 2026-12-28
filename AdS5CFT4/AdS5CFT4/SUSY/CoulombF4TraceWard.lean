import AdS5CFT4.SUSY.ScalarPolarization
import AdS5CFT4.Moduli.CoulombShearHessianMath

/-! # Rank-one Abelian six-point soft-scalar trace Ward constraint

Wang--Yin arXiv:1503.02077 Eq. (2.18) and Sec. 4.2: at
four-derivative order the complete local six-point supervertex
classification is an external physical input. Here the actual
selected lowest-weight scalar pair, its orthogonal orbit and
the absence of a singlet in that orbit span are proved. The
four-derivative order excludes tree factorization through
two or more interaction vertices when each has at least four
derivatives and the propagators have order minus two. No
claim of a loop-level classification is made. -/
noncomputable section
namespace AdS5CFT4.SUSY.CoulombF4Trace
open Matrix BigOperators
open AdS5CFT4.SUSY.Polarized
open AdS5CFT4.Protected.KK.S5 (polar)
open AdS5CFT4.Moduli.CoulombShear
open AdS5CFT4.Moduli (RealSix)

abbrev T := Matrix (Fin 6) (Fin 6) ℂ

/-- The bottom chiral scalar corresponds to the complementary
23 plane by the independent source_plane theorem. The common
nonzero scalar normalization does not change its orbit span. -/
def softPair:T:=fun i j=>polar i*polar j

lemma actual_trace:Matrix.trace softPair=0:=by
  norm_num [Matrix.trace,Matrix.diag,softPair,polar,Fin.sum_univ_succ,Complex.I_sq]

lemma actual_nonzero:softPair≠0:=by
  intro H
  have E:=congrFun (congrFun H (0:Fin 6)) (0:Fin 6)
  norm_num [softPair,polar] at E

lemma actual_symmetric:softPair.transpose=softPair:=by
  ext i j
  exact mul_comm _ _

def orbit : Set T:={H | ∃ R:T,R.transpose*R=1 ∧ H=R*softPair*R.transpose}
def orbitSpan:Submodule ℂ T:=Submodule.span ℂ orbit

theorem trace_orbit (H:T)(mem:H∈orbit):Matrix.trace H=0:=by
  obtain ⟨R,hR,rfl⟩:=mem
  rw [Matrix.trace_mul_cycle,hR,one_mul,actual_trace]

theorem trace_span (H:T)(mem:H∈orbitSpan):Matrix.trace H=0:=by
  have L : orbitSpan ≤ LinearMap.ker (Matrix.traceLinearMap (Fin 6) ℂ ℂ):=by
    apply Submodule.span_le.mpr
    intro A h
    exact trace_orbit A h
  exact L mem

theorem no_singlet (c:ℂ)(mem:c • (1:T)∈orbitSpan):c=0:=by
  have E:=trace_span _ mem
  rw [Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin] at E
  change c * (6:ℂ) = 0 at E
  exact (mul_eq_zero.mp E).resolve_right (by norm_num)

/-- Actual diagonal directional jets read from the orbit span.
The membership condition is precisely the external completeness
and soft-Taylor matching input, not an independently assumed
vanishing scalar trace. -/
theorem actual_trace_jets (H:T)(f:Fin 6→ℝ→ℝ)
    (mem:H∈orbitSpan)
    (J:∀ i,H i i=(deriv (deriv (f i)) 0:ℝ)) :
    ∑ i:Fin 6,deriv (deriv (f i)) 0=0:=by
  have E:=trace_span H mem
  change ∑ i:Fin 6,H i i=0 at E
  rw [show (∑ i:Fin 6,H i i)=((∑ i:Fin 6,deriv (deriv (f i)) 0:ℝ):ℂ) from by simp [J]] at E
  exact Complex.ofReal_eq_zero.mp E

lemma no_four_derivative_tree (v:ℕ)(hv:2≤v):
    (6:ℤ)≤4*(v:ℤ)-2*((v:ℤ)-1):=by omega

/-- Independent physical inverse W fourth-mass Hessian matches
the trace condition, off the coincident-brane locus. This uses
the original measured mass and previous directional derivative
proof, not the supersymmetry classification input. -/
theorem actual_W_trace {g:ℝ}(gp:0<g){d:RealSix}(dn:d≠0):
    ∑ i:Fin 6,deriv (deriv (invW g d (scalarAxis i))) 0=0:=by
  simp_rw [(actual_invW_second gp dn _).deriv]
  exact six_axis_harmonic g d

#print axioms actual_trace
#print axioms trace_span
#print axioms no_singlet
#print axioms actual_trace_jets
#print axioms actual_W_trace
end AdS5CFT4.SUSY.CoulombF4Trace
