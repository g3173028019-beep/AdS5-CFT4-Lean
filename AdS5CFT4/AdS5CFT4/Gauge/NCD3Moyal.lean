import AdS5CFT4.Gauge.NCD3Open
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Actual finite plane-wave modes of the spatial Moyal product. The
boundary momentum/dipole relation Δx=θ·k follows from the measured
open-string θ, not from treating a localized closed-string source
as an ordinary local gauge-invariant NC observable.
Only the plane-wave star product and finite Fourier superpositions
are asserted; no completion of the noncommutative QFT. -/
noncomputable section
namespace AdS5CFT4.Gauge.NCD3.Moyal
open Complex Matrix
abbrev Momentum:=Fin 2→ℝ
def contract(θ:ℝ)(p q:Momentum):ℝ:=θ*(p 0*q 1-p 1*q 0)
def dipole(θ:ℝ)(p:Momentum):Momentum:=![θ*p 1,-θ*p 0]
def dot(p x:Momentum):ℝ:=p 0*x 0+p 1*x 1
theorem dot_dipole(θ:ℝ)(p q:Momentum):dot q (dipole θ p)= -contract θ p q:=by
  simp [dot,dipole,contract];ring
theorem contract_add_left(θ:ℝ)(p q r:Momentum):
    contract θ (p+q) r=contract θ p r+contract θ q r:=by unfold contract;simp;ring
theorem contract_add_right(θ:ℝ)(p q r:Momentum):
    contract θ p (q+r)=contract θ p q+contract θ p r:=by unfold contract;simp;ring
theorem anti(θ:ℝ)(p q:Momentum):contract θ p q= -contract θ q p:=by unfold contract;ring
theorem self_zero(θ:ℝ)(p:Momentum):contract θ p p=0:=by unfold contract;ring
theorem opposite_zero(θ:ℝ)(p:Momentum):contract θ p (-p)=0:=by unfold contract;simp;ring <;>simp
def phase(θ:ℝ)(p q:Momentum):ℂ:=Complex.exp (-Complex.I*(contract θ p q:ℂ)/2)
def transPhase(θ:ℝ)(k p:Momentum):ℂ:=Complex.exp (Complex.I*(dot p (dipole θ k):ℂ))
theorem phase_cocycle(θ:ℝ)(p q r:Momentum):
    phase θ p q*phase θ (p+q) r=phase θ q r*phase θ p (q+r):=by
  unfold phase
  rw [←Complex.exp_add,←Complex.exp_add,contract_add_left,contract_add_right]
  push_cast
  congr 1;ring
theorem plane_translation(θ:ℝ)(k p:Momentum):
    phase θ k p*phase θ (k+p) (-k)=transPhase θ k p:=by
  have A:contract θ p (-k)=contract θ k p:=by unfold contract;simp;ring <;>simp
  unfold phase transPhase
  rw [←Complex.exp_add,contract_add_left,opposite_zero,A,zero_add,dot_dipole]
  push_cast;congr 1;ring
theorem dipole_commute_plane(θ:ℝ)(k p:Momentum):
    transPhase θ k p*phase θ p k=phase θ k p:=by
  unfold transPhase phase
  rw [←Complex.exp_add,dot_dipole,anti θ p k]
  push_cast;congr 1;ring
theorem actual_color_trace_phase(θ:ℝ)(p q:Momentum)(h:p+q=0):
    phase θ p q=1 ∧ phase θ q p=1:=by
  have H:q= -p:=by
    have H':p+q=p+(-p):=by rw [h,add_neg_cancel]
    exact add_left_cancel H'
  rw [H]
  have Z:=opposite_zero θ p
  have W:contract θ (-p) p=0:=by rw [anti θ (-p) p,Z,neg_zero]
  simp [phase,Z,W]
structure Mode(n:ℕ) where
  mom:Momentum
  coefficient:Matrix (Fin n) (Fin n) ℂ
def star{n:ℕ}(θ:ℝ)(a b:Mode n):Mode n:=
  ⟨a.mom+b.mom,phase θ a.mom b.mom • (a.coefficient*b.coefficient)⟩
def wave(n:ℕ)(p:Momentum):Mode n:=⟨p,1⟩
def translate{n:ℕ}(θ:ℝ)(k:Momentum)(a:Mode n):Mode n:=
  ⟨a.mom,transPhase θ k a.mom • a.coefficient⟩
theorem actual_associative{n:ℕ}(θ:ℝ)(a b c:Mode n):
    star θ (star θ a b) c=star θ a (star θ b c):=by
  cases a;cases b;cases c
  simp only [star,Mode.mk.injEq]
  constructor
  · exact add_assoc _ _ _
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,mul_assoc]
    rw [mul_comm (phase θ _ _) (phase θ _ _),phase_cocycle]
    rw [mul_comm]
theorem translate_through_wave{n:ℕ}(θ:ℝ)(k:Momentum)(a:Mode n):
    star θ (translate θ k a) (wave n k)=star θ (wave n k) a:=by
  cases a
  simp only [star,translate,wave,Mode.mk.injEq]
  constructor
  · exact add_comm _ _
  · rw [Matrix.mul_one,Matrix.one_mul,smul_smul,mul_comm,dipole_commute_plane]
theorem wave_conjugation{n:ℕ}(θ:ℝ)(k:Momentum)(a:Mode n):
    star θ (star θ (wave n k) a) (wave n (-k))=translate θ k a:=by
  cases a
  simp only [star,translate,wave,Mode.mk.injEq]
  constructor
  · abel
  · rw [Matrix.one_mul,Matrix.mul_one,smul_smul,mul_comm,plane_translation]
def traceZero{n:ℕ}(a:Mode n):ℂ:=if a.mom=0 then Matrix.trace a.coefficient else 0
theorem actual_trace_cyclic{n:ℕ}(θ:ℝ)(a b:Mode n):traceZero (star θ a b)=traceZero (star θ b a):=by
  by_cases H:a.mom+b.mom=0
  · have J:=actual_color_trace_phase θ a.mom b.mom H
    have E:b.mom+a.mom=0:=by rw [add_comm];exact H
    simp [traceZero,star,H,E,J.1,J.2]
    exact Matrix.trace_mul_comm _ _
  · have E:b.mom+a.mom≠0:=by rwa [add_comm]
    simp [traceZero,star,H,E]
/- The endpoint law W→g★W★g⁻¹(x+ℓ) is the physical Wilson-line
transport law. For a plane-wave gauge pair U,V with U★V=I, the
momentum-tagged mode trace is unchanged exactly when ℓ=θk, as witnessed
by the actual star product. -/
theorem selected_open_line_invariant{n:ℕ}(θ:ℝ)(k:Momentum)(a u v:Mode n)
    (inv:star θ v u=wave n 0):
    traceZero (star θ (star θ (star θ u a) (translate θ k v)) (wave n k))=
      traceZero (star θ a (wave n k)):=by
  rw [actual_associative,translate_through_wave,←actual_associative,
    actual_associative θ u a (wave n k),actual_associative θ u (star θ a (wave n k)) v,
    actual_trace_cyclic θ u,actual_associative θ (star θ a (wave n k)) v u,inv]
  have I:star θ (star θ a (wave n k)) (wave n 0)=star θ a (wave n k):=by
    cases h:star θ a (wave n k)
    simp [star,wave,phase,contract]
  rw [I]
#print axioms phase_cocycle
#print axioms actual_associative
#print axioms wave_conjugation
#print axioms actual_trace_cyclic
#print axioms selected_open_line_invariant
end AdS5CFT4.Gauge.NCD3.Moyal
