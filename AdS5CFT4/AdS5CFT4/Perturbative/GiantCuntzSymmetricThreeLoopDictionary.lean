import AdS5CFT4.Perturbative.GiantCuntzThreeLoopMatrix
import AdS5CFT4.Perturbative.GiantChordHigherJet

/-! Independent three-loop selected symmetric one-slot comparison:
actual projected wavefunction response and the genuine three-loop
matrix term cancel, giving the third energy coefficient of the
classically derived NG chord. No all-loop wavefunction protection. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantCuntz.OneSlot
open Complex Real Filter
open scoped Topology

theorem chord_norm_sq(a:ℝ):‖(a:ℂ)-(-(a:ℂ))‖^2=4*a^2:=by
  rw [show (a:ℂ)-(-(a:ℂ))=((2*a:ℝ):ℂ) by push_cast;ring,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

theorem symmetric_actual_three_loop(a:ℝ):
    Tendsto (fun t=>(GiantChord.chordEnergy (-(a:ℂ)) (a:ℂ) 2 (4*Real.pi^2*t)-
      2-t*a^2+t^2*a^4/4)/t^3) (𝓝[>] 0)
      (𝓝 (((cubicBondExpectation a+projectorExpectation a)/16+
        h2 a (firstCorrection a) 0).re)):=by
  rw [actual_third_cancellation]
  simp_rw [GiantChord.scaled_actual_chord,chord_norm_sq]
  have T:=GiantChord.third_jet 2 (4*a^2) (by norm_num) (by positivity)
  convert T using 1
  · funext t
    ring
  · norm_num [Complex.div_re,←Complex.ofReal_pow] <;>ring

#print axioms symmetric_actual_three_loop
end AdS5CFT4.Perturbative.GiantCuntz.OneSlot
