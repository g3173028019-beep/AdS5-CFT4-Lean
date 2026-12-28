import AdS5CFT4.Protected.ThreeScalarFtermEvaluation
/-! The chosen actual centered trace invariant has a nonzero
gauge-invariant harmonic representative of the finite-N
holomorphic one-loop Hamiltonian. The representative shares the
same measured Cartan evaluation; its interacting norm is not
identified with the raw determinant norm. -/
noncomputable section
namespace AdS5CFT4.Protected.ThreeScalarGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.HolomorphicFterm
open AdS5CFT4.Perturbative.HolomorphicTraceless
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000 in
lemma gauge_trace_pair{N:ℕ}(U:Matrix (Fin N) (Fin N) ℂ)(hU:colorUnit U)(i j:Fin 3):
 gauge U ((letter (ι:=Fin N) i*letter j).trace)=(letter (ι:=Fin N) i*letter j).trace:=by
 rw [AddMonoidHom.map_trace]
 change (((letter (ι:=Fin N) i*letter j).map (gauge U))).trace=_
 rw [Matrix.map_mul,actual_letter_change,actual_letter_change]
 let A:Matrix (Fin N) (Fin N) (PP N):=constM U
 let B:Matrix (Fin N) (Fin N) (PP N):=constM Uᴴ
 have BA:B*A=1:=(constM_inv (F:=Fin 3) U hU).2
 change ((A*letter i*B)*(A*letter j*B)).trace=_
 calc
  _=(A*letter i*letter j*B).trace:=by
   apply congrArg Matrix.trace
   simp only [Matrix.mul_assoc]
   rw [←Matrix.mul_assoc B A,BA,Matrix.one_mul]
  _=_:=by
   rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,←Matrix.mul_assoc,BA,Matrix.one_mul]

theorem raw_gauge{N:ℕ}(U:Matrix (Fin N) (Fin N) ℂ)(hU:colorUnit U):
 gauge U (raw N)=raw N:=by
 rw [raw,AlgHom.map_det]
 apply congrArg Matrix.det
 apply Matrix.ext
 intro i j
 exact gauge_trace_pair U hU i j

theorem centered_gauge(N:ℕ)[NeZero N]:SUInvariant (centered N):=by
 intro U hU hdet
 change gauge U (P (raw N))=P (raw N)
 rw [←gauge_projection U hU,raw_gauge U hU]

theorem actual_nonzero_harmonic{N:ℕ}[NeZero N](hN:4≤N):
 ∃!q:Slice (Fin 3) (Fin N),SUInvariant q∧HSU q=0∧centered N-q∈FidealSU∧
   eval (entry (witness hN)) q.val=4 ∧ 0<(innerSU q q).re:=by
 obtain ⟨q,hq,hu⟩:=physical_SU_representative (centered N) (centered_gauge N)
 have eval4:eval (entry (witness hN)) q.val=4:=by
   have E:=ideal_eval_zero (witness hN) _ (FidealSU_val _ hq.2.2)
   change eval (entry (witness hN)) ((centered N).val-q.val)=0 at E
   rw [map_sub,centered_witness hN] at E
   linear_combination -E
 have nz:q.val≠0:=by
   intro E
   rw [E,map_zero] at eval4
   norm_num at eval4
 refine ⟨q,⟨hq.1,hq.2.1,hq.2.2,eval4,Gaussian.self_pos _ nz⟩,?_⟩
 intro r hr
 exact hu r ⟨hr.1,hr.2.1,hr.2.2.1⟩

#print axioms raw_gauge
#print axioms actual_nonzero_harmonic
end AdS5CFT4.Protected.ThreeScalarGram
