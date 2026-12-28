import AdS5CFT4.Perturbative.CuspQuantumSymbols
import AdS5CFT4.Perturbative.CuspWeingarten
import AdS5CFT4.Perturbative.CuspDictionary

/-! # First worldsheet-loop correction to the strong null cusp

Use the same proper area and the same finite fundamental-string log-cutoff
normalization that gave f₀=√λ/π classically. Integrate the actual Fourier
matrix symbols with d²p/(2π)² on a circular annulus. Its mass supertrace cancels
both UV divergences, while the IR end of the five massless modes is integrable.
The standard GS action, Euclidean contour and Gaussian measure are inputs.
No all-order remainder bound or independent finite-spin one-loop spectrum is claimed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Q
open Real Filter Set
open scoped Topology Interval
set_option linter.unusedSimpArgs false

def annulus (a b : ℝ) := (∫ θ in 0..2*π,∫ r in sqrt a..sqrt b,
  r*traceLog (r*cos θ) (r*sin θ))/(2*π)^2

theorem annulus_det {a b : ℝ} (A : 0<a) (B : 0<b) : annulus a b=determinantCut a b :=by
  have sa:=Real.sqrt_pos.2 A
  have sb:=Real.sqrt_pos.2 B
  have pos {r : ℝ} (h : r∈uIcc (sqrt a) (sqrt b)) : 0<r:=lt_of_lt_of_le (lt_min sa sb) h.1
  have angle (θ : ℝ) : (∫ r in sqrt a..sqrt b,r*traceLog (r*cos θ) (r*sin θ))=(ant b-ant a)/4 :=by
    have H : (∫ r in sqrt a..sqrt b,r*traceLog (r*cos θ) (r*sin θ))=
       (∫ r in sqrt a..sqrt b,r*logs (r^2)/2) :=by
      apply intervalIntegral.integral_congr;intro r h;dsimp only;rw [radial_symbol r θ (pos h)];ring
    rw [H]
    have D (r : ℝ) (P : 0<r) : HasDerivAt (fun r=>ant (r^2)/4) (r*logs (r^2)/2) r :=by
      convert ((ant_deriv (sq_pos_of_pos P)).comp r ((hasDerivAt_id' r).pow 2)).div_const 4 using 1
      · rfl
      · simp;ring
    have c : ContinuousOn (fun r : ℝ=>r*logs (r^2)/2) (uIcc (sqrt a) (sqrt b)) :=by
      intro r h;apply ContinuousAt.continuousWithinAt;have :=pos h
      unfold logs;fun_prop (disch:=positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r h=>D r (pos h)) c.intervalIntegrable,
      Real.sq_sqrt A.le,Real.sq_sqrt B.le];ring
  simp only [annulus,angle,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [determinant_reg A B];field_simp [Real.pi_ne_zero];ring

/-- The unit log-light-ray rectangle is 1/4 of the actual proper area.
Its geometric conversion to the high-spin convention is independently eight. -/
def fundamentalOneLoopCut (a b : ℝ) := lightElement 0 0*annulus a b

theorem one_loop_strong_cusp {ι : Type*} {l : Filter ι} {a b : ι→ℝ}
    (ir : Tendsto a l (𝓝[>] (0:ℝ))) (uv : Tendsto b l atTop) (T : ℝ) :
    Tendsto (fun i=>8*(fundStringUnit T+fundamentalOneLoopCut (a i) (b i))) l
      (𝓝 (T/π-3*log 2/π)) :=by
  have H:=((((cutoff_removal ir uv).const_mul (1/4:ℝ)).const_add (T/(8*π))).const_mul 8)
  rw [show 8*(T/(8*π)+1/4*(-3*log 2/(2*π)))=T/π-3*log 2/π by ring] at H
  apply H.congr'
  filter_upwards [ir.eventually self_mem_nhdsWithin,uv.eventually (eventually_gt_atTop (0:ℝ))] with i ele eb
  rw [fundamentalOneLoopCut,light_element,(string_unit _).1,annulus_det ele eb]

end AdS5CFT4.Perturbative.NullCusp.Q
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.one_loop_strong_cusp
