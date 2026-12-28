import AdS5CFT4.SUSY.OTOCTraceData
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
/-! At real time, the genuinely Hermitian physical probes have a
real regulated OTOC by actual conjugate transpose and cyclic trace. -/
noncomputable section
open BigOperators Matrix Complex
open scoped ComplexConjugate
namespace AdS5CFT4.SUSY.OTOC
variable {J:Type*} [Fintype J] [DecidableEq J]

lemma y_star(d:TraceData J)(j:J):star (y d j)=y d j:=by
  unfold y
  rw [Complex.star_def,←Complex.exp_conj]
  simp [map_ofNat]

lemma Y_hermitian(d:TraceData J):(Y d)ᴴ=Y d:=by
  unfold Y
  rw [diagonal_conjTranspose]
  congr 1
  funext j
  exact y_star d j

theorem actual_wave_hermitian(d:TraceData J)(hW:d.Wᴴ=d.W)(t:ℝ):
    (wave d t)ᴴ=wave d t:=by
  ext i j
  have H:=congrArg (fun M:Matrix J J ℂ=>M i j) hW
  change star (d.W j i)=d.W i j at H
  rw [Complex.star_def] at H
  simp only [Matrix.conjTranspose_apply,wave,Complex.star_def,map_mul,←Complex.exp_conj,
    Complex.conj_I,Complex.conj_ofReal,H]
  congr 2
  push_cast
  ring

lemma trace_reverse_square(A B:Matrix J J ℂ):
    Matrix.trace ((A*B)*(A*B))=Matrix.trace ((B*A)*(B*A)):=by
  rw [Matrix.mul_assoc A B (A*B),Matrix.trace_mul_comm A]
  congr 1
  simp only [Matrix.mul_assoc]

theorem actual_OTOC_real(d:TraceData J)(hV:d.Vᴴ=d.V)(hW:d.Wᴴ=d.W)(t:ℝ):
    star (physical d t)=physical d t:=by
  unfold physical raw
  rw [Complex.star_def,map_div₀,Complex.conj_ofReal]
  congr 1
  -- Conjugate the actual matrix trace, then use cyclicity once.
  change star (Matrix.trace (block d t*block d t))=_
  rw [←Matrix.trace_conjTranspose,actual_trace_block]
  simp only [Matrix.conjTranspose_mul,Y_hermitian,hV,actual_wave_hermitian d hW t]
  have H:=trace_reverse_square (wave d t) (Y d*d.V*Y d)
  simpa only [Matrix.mul_assoc] using H

#print axioms actual_wave_hermitian
#print axioms actual_OTOC_real
end AdS5CFT4.SUSY.OTOC
