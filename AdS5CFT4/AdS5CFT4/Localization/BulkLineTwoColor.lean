import AdS5CFT4.Localization.KonishiLineColor
/-! Literal six-index finite-color connected diagram: one scalar
bulk-bulk propagator, one line attachment from each quadratic trace,
with four choices of contracted bulk leg and one fixed Wilson endpoint
ordering. The traceless propagator is an actual half-projector. -/
noncomputable section
open Finset Matrix
namespace AdS5CFT4.Localization.BulkLineTwo
open AdS5CFT4.Perturbative.NullCusp AdS5CFT4.Localization.DefectWeak AdS5CFT4.Localization.KonishiLine

theorem covariance_trace{N:ℕ}(H:0<N)(i j:Fin N):
    (∑k:Fin N,cov i j k k)=0:=by
  unfold cov
  rw [←sum_div,sum_sub_distrib]
  have E(k:Fin N):kδ i k*kδ j k=if k=i then kδ i j else 0:=by
    unfold kδ;by_cases K:k=i
    · subst k;by_cases J:j=i
      · subst j;simp
      · simp [J,Ne.symm J]
    · simp [K,Ne.symm K]
  simp_rw [E]
  simp [kδ,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast H.ne'] <;> ring

theorem contract_pair{N:ℕ}(H:0<N)(i j k l:Fin N):
    (∑a:Fin N,∑b:Fin N,cov j i a b*cov l k b a)=cov l k j i/2:=by
  let A:M N:=fun x y↦cov l k x y
  have E:A.trace=0:=by
    unfold A Matrix.trace Matrix.diag;exact covariance_trace H l k
  have C:=trace_dual A j i
  change _=(cov l k j i-kδ j i*A.trace/N)/2 at C
  rw [E,mul_zero,zero_div,sub_zero] at C
  exact C

theorem delta_sym {N:ℕ}(i j:Fin N):kδ i j=kδ j i:=by
  by_cases H:i=j
  · subst j;rfl
  · simp [kδ,H,Ne.symm H]
theorem cov_exchange{N:ℕ}(i j k l:Fin N):cov l k j i=cov j i l k:=by
  unfold cov
  rw [delta_sym l i,delta_sym k j]
  ring
def oneOrdering(N:ℕ):ℝ:=
  4*(∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,∑a:Fin N,∑b:Fin N,
           cov i j k l*cov j i a b*cov l k b a)/N
theorem original_color{N:ℕ}(H:0<N):oneOrdering N=lineTraceColor N:=by
  unfold oneOrdering lineTraceColor localTraceColor fourColor
  have E(i j k l:Fin N):
      (∑a:Fin N,∑b:Fin N,cov i j k l*cov j i a b*cov l k b a)=cov i j k l*cov j i l k/2:=by
    simp_rw [mul_assoc,←mul_sum,contract_pair H,cov_exchange]
    ring
  simp_rw [E,←su_col,←sum_div]
  ring

#print axioms covariance_trace
#print axioms contract_pair
#print axioms original_color
end AdS5CFT4.Localization.BulkLineTwo
