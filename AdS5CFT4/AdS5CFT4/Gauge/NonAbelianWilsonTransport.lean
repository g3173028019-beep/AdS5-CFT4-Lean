import AdS5CFT4.Perturbative.StringTransportJet
import Mathlib.Analysis.Normed.Operator.Mul

/-! Actual non-Abelian path-ordered parallel transport on a finite
radial interval s∈[0,R] measured from the UV cutoff. The generic
Banach Dyson factorial estimates, endpoint ODE, uniqueness and
parameter differentiation are genuinely reused from the earlier
StringOrderedTransport / StringTransportODE / StringTransportJet
leaves; no integrable-string or flatness assumption is imported.
Here their generator is actual LEFT matrix multiplication by the
connection, rather than the spectral/Lax transport.
Exterior sign convention Dψ=dψ−Aψ, so U′=AU and the oppositely
oriented UV Wilson dressing is U⁻¹ψ. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonAbelianWilson
open Set Filter
open AdS5CFT4.Perturbative.StringLax.Ordered
open scoped Topology

variable {A:Type*}[NormedRing A][NormedAlgebra ℝ A][CompleteSpace A]

def leftMap:A→L[ℝ]Op A:=ContinuousLinearMap.mul ℝ A
def rightMap:A→L[ℝ]Op A:=(ContinuousLinearMap.mul ℝ A).flip
def left (B:ℝ→A):ℝ→Op A:=fun s=>leftMap (B s)
def rightMinus (B:ℝ→A):ℝ→Op A:=fun s=> -(rightMap (B s))
def comm (B:ℝ→A):ℝ→Op A:=fun s=>leftMap (B s)-rightMap (B s)
def U (B:ℝ→A)(s:ℝ):A:=T (left B) 1 s
def V (B:ℝ→A)(s:ℝ):A:=T (rightMinus B) 1 s

theorem left_cont {B:ℝ→A}(C:Continuous B):Continuous (left B):=leftMap.continuous.comp C
theorem right_cont {B:ℝ→A}(C:Continuous B):Continuous (rightMinus B):=(rightMap.continuous.comp C).neg
theorem comm_cont {B:ℝ→A}(C:Continuous B):Continuous (comm B):=
  (leftMap.continuous.comp C).sub (rightMap.continuous.comp C)

theorem initial (B:ℝ→A):U B 0=1 ∧ V B 0=1:=⟨at_zero _ _,at_zero _ _⟩

theorem actual_forward {B:ℝ→A}(C:Continuous B){R:ℝ}(hR:0≤R){s:ℝ}(hs:s∈Icc 0 R):
    HasDerivWithinAt (U B) (B s*U B s) (Icc 0 R) s:=on_interval (left_cont C) hR 1 hs

theorem actual_reverse {B:ℝ→A}(C:Continuous B){R:ℝ}(hR:0≤R){s:ℝ}(hs:s∈Icc 0 R):
    HasDerivWithinAt (V B) (-(V B s*B s)) (Icc 0 R) s:=on_interval (right_cont C) hR 1 hs

theorem forward_unique {B:ℝ→A}(C:Continuous B){R:ℝ}(hR:0≤R){W:ℝ→A}
    (init:W 0=1)(D:∀s∈Icc 0 R,HasDerivWithinAt W (B s*W s) (Icc 0 R) s):
    EqOn W (U B) (Icc 0 R):=unique (left_cont C) hR D init

theorem reverse_unique {B:ℝ→A}(C:Continuous B){R:ℝ}(hR:0≤R){W:ℝ→A}
    (init:W 0=1)(D:∀s∈Icc 0 R,HasDerivWithinAt W (-(W s*B s)) (Icc 0 R) s):
    EqOn W (V B) (Icc 0 R):=unique (right_cont C) hR D init

theorem actual_forward_cont {B:ℝ→A}(C:Continuous B){R:ℝ}(hR:0≤R):
    ContinuousOn (U B) (Icc 0 R):=fun s hs=>(actual_forward C hR hs).continuousWithinAt

theorem actual_reverse_cont {B:ℝ→A}(C:Continuous B){R:ℝ}(hR:0≤R):
    ContinuousOn (V B) (Icc 0 R):=fun s hs=>(actual_reverse C hR hs).continuousWithinAt

theorem derivative_zero_const {W:ℝ→A}{R:ℝ}(hR:0≤R)
    (D:∀s∈Icc 0 R,HasDerivWithinAt W 0 (Icc 0 R) s):
    ∀s∈Icc 0 R,W s=W 0:=by
  have H:=unique (B:=fun _=>(0:Op A)) continuous_const hR
    (u:=W) (v:=W 0) (fun s hs=>by simpa using D s hs) rfl
  have Q:=unique (B:=fun _=>(0:Op A)) continuous_const hR
    (u:=fun _=>W 0) (v:=W 0) (fun s hs=>by simpa using hasDerivWithinAt_const s (Icc 0 R) (W 0)) rfl
  intro s hs
  exact (H hs).trans (Q hs).symm

theorem actual_inverse {B:ℝ→A}(C:Continuous B){R:ℝ}(hR:0≤R){s:ℝ}(hs:s∈Icc 0 R):
    V B s*U B s=1 ∧ U B s*V B s=1:=by
  have D (t:ℝ)(ht:t∈Icc 0 R):HasDerivWithinAt (fun t=>V B t*U B t) 0 (Icc 0 R) t:=by
    apply ((actual_reverse C hR ht).mul (actual_forward C hR ht)).congr_deriv
    noncomm_ring
  have ini:=initial B
  constructor
  · rw [derivative_zero_const hR D s hs,ini.1,ini.2,one_mul]
  · have H (t:ℝ)(ht:t∈Icc 0 R):
        HasDerivWithinAt (fun t=>U B t*V B t) (comm B t (U B t*V B t)) (Icc 0 R) t:=by
      apply ((actual_forward C hR ht).mul (actual_reverse C hR ht)).congr_deriv
      change (B t*U B t)*V B t+U B t*(-(V B t*B t))=
        B t*(U B t*V B t)-(U B t*V B t)*B t
      noncomm_ring
    have Q:=unique (comm_cont C) hR H (by rw [ini.1,ini.2,mul_one])
    have Z:=unique (comm_cont C) hR (u:=fun _=>1) (v:=1)
      (fun t ht=>by
        have E:comm B t (1:A)=0:=by change B t*1-1*B t=0; simp
        rw [E];exact hasDerivWithinAt_const t (Icc 0 R) (1:A)) rfl
    exact (Q hs).trans (Z hs).symm

#print axioms actual_forward
#print axioms reverse_unique
#print axioms actual_inverse
end AdS5CFT4.Gauge.NonAbelianWilson
