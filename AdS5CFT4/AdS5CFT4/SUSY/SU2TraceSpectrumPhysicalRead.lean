import AdS5CFT4.SUSY.SU2TraceSpectrumComplete

/-! Saturation of the actual SU(2) holomorphic spectrum:
the finite faithful rank-two trace space has exactly one
line at each of the computed energies. Any true physical
eigenpolynomial must lie on one of these lines. No trace
relation is discarded at finite color. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.SU2Trace BMN
open Finset MvPolynomial
open scoped BigOperators

theorem actual_physical_eigenline (p q r:ℕ)(hr:r≤1)(f:P3)(μ:ℂ)(F:f≠0)
    (W:IsWeightedHomogeneous wABC f (2*p+r,2*q+r))
    (E:∀ X Z:M,X.trace=0→Z.trace=0→ readAt X Z (oneLoop (traceEmbedding f))=
      μ*readAt X Z (traceEmbedding f)):
    ∃ i:Fin (min p q+1), μ=levelValue (p+q+r) i ∧
      ∃z:ℂ,z≠0∧f=z • towerFamily p q r i:=by
  have E0:physicalLinear f=μ • f:=by
    change physicalOp f=μ • f
    apply sub_eq_zero.mp
    apply no_trace_relation
    intro X Z hX hZ
    rw [map_sub,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,
      ←rank_two_actual_D2 _ X Z hX hZ,E X Z hX hZ,actual_embedding]
    simp [evalRing]
  have V:=actual_full_eigenbasis p q r hr
  have mem:f∈Submodule.span ℂ (Set.range (towerFamily p q r)):=by rw [V.2.1];exact W
  obtain ⟨c,C⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  have A:=congrArg physicalLinear C
  rw [map_sum,E0,←C,smul_sum] at A
  have H(i:Fin (min p q+1)):physicalLinear (towerFamily p q r i)=
      levelValue (p+q+r) i • towerFamily p q r i:=by
    simpa [physicalLinear,Algebra.smul_def,MvPolynomial.algebraMap_eq] using V.2.2 i
  simp_rw [LinearMap.map_smul,H,smul_smul] at A
  have eqc(i:Fin (min p q+1)):c i*levelValue (p+q+r) i=μ*c i:=
    V.1.eq_coords_of_eq A i
  obtain ⟨i,I⟩:∃ i,c i≠0:=by
    by_contra! N
    apply F
    rw [←C]
    simp [N]
  have key(j:Fin (min p q+1))(h:c j≠0):μ=levelValue (p+q+r) j:=by
    have R:=eqc j
    rw [mul_comm μ] at R
    exact (mul_left_cancel₀ h R).symm
  use i,key i I,c i,I
  rw [sum_eq_single i] at C
  · exact C.symm
  · intro j hj NE
    have Z:c j=0:=by by_contra W;exact NE (levelValue_injective p q r ((key j W).symm.trans (key i I)))
    simp [Z]
  · simp

def strippedEnergy(d k:ℕ):ℝ:=4*(k:ℝ)*(2*(d:ℝ)-2*(k:ℝ)+1)
def oneLoopAnomalous(g:ℝ)(d k:ℕ):ℝ:=g^2/(8*Real.pi^2)*strippedEnergy d k

lemma energy_re(d k:ℕ):levelValue d k=(strippedEnergy d k:ℂ):=by
  simp [levelValue,strippedEnergy]

theorem positive_nonprotected_energy(p q r k:ℕ)(K:0<k)(B:k≤min p q):
    0<strippedEnergy (p+q+r) k:=by
  have S:2*k≤p+q+r:=by omega
  have R:(0:ℝ)<k:=by exact_mod_cast K
  have L:2*(k:ℝ)≤(p+q+r:ℕ):=by exact_mod_cast S
  unfold strippedEnergy
  exact mul_pos (mul_pos (by norm_num) R) (by push_cast at L ⊢;linarith)

lemma konishi_normalization(g:ℝ):
    oneLoopAnomalous g 2 1=3*(2*g^2)/(4*Real.pi^2):=by
  unfold oneLoopAnomalous strippedEnergy
  norm_num
  ring

#print axioms actual_physical_eigenline
#print axioms positive_nonprotected_energy
#print axioms konishi_normalization
end AdS5CFT4.SUSY.SU2TraceSpectrum
