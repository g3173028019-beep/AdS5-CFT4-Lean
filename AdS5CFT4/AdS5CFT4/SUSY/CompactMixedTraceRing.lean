import AdS5CFT4.SUSY.CompactMixedTraceWord

/-! Genuine trace algebra normal form. Every mixed
multi-trace is an integer linear combination of
radial multiples of 1, U, V, T. This is derived from
the exact graded matrix word reduction and measured
finite-color product table, without assuming a trace
invariant Hilbert series. -/
namespace AdS5CFT4.SUSY.CompactTrace
open Matrix BigOperators
variable {A:Type*}[Ring A](S:Six A)

inductive TraceNormal : A→Prop where
  | one:TraceNormal 1
  | u:TraceNormal (uOp S)
  | v:TraceNormal (vOp S)
  | t:TraceNormal (tOp S)
  | zero:TraceNormal 0
  | add {M N}:TraceNormal M→TraceNormal N→TraceNormal (M+N)
  | neg {M}:TraceNormal M→TraceNormal (-M)
  | radial {M}:TraceNormal M→TraceNormal (qOp S*M)

lemma traceNormal_natMul{a:A}(H:TraceNormal S a)(n:ℕ):TraceNormal S ((n:A)*a):=by
  induction n with
  | zero=>simpa using (TraceNormal.zero (S:=S))
  | succ n ih=>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact TraceNormal.add ih H

theorem u_mul_normal{a:A}(H:TraceNormal S a):TraceNormal S (uOp S*a):=by
  induction H with
  | one=>simpa using (TraceNormal.u (S:=S))
  | u=>rw [u_square];exact TraceNormal.zero
  | v=>rw [u_v];exact traceNormal_natMul S (TraceNormal.radial TraceNormal.t) 4
  | t=>rw [u_t];exact TraceNormal.zero
  | zero=>simpa using (TraceNormal.zero (S:=S))
  | add h k ih ik=>rw [mul_add];exact TraceNormal.add ih ik
  | neg h ih=>rw [mul_neg];exact TraceNormal.neg ih
  | radial h ih=>rw [←mul_assoc,←q_u,mul_assoc];exact TraceNormal.radial ih

theorem v_mul_normal{a:A}(H:TraceNormal S a):TraceNormal S (vOp S*a):=by
  induction H with
  | one=>simpa using (TraceNormal.v (S:=S))
  | u=>rw [v_u];exact traceNormal_natMul S (TraceNormal.radial TraceNormal.t) 4
  | v=>rw [v_square];exact TraceNormal.zero
  | t=>rw [v_t];exact TraceNormal.zero
  | zero=>simpa using (TraceNormal.zero (S:=S))
  | add h k ih ik=>rw [mul_add];exact TraceNormal.add ih ik
  | neg h ih=>rw [mul_neg];exact TraceNormal.neg ih
  | radial h ih=>rw [←mul_assoc,←q_v,mul_assoc];exact TraceNormal.radial ih

theorem t_mul_normal{a:A}(H:TraceNormal S a):TraceNormal S (tOp S*a):=by
  induction H with
  | one=>simpa using (TraceNormal.t (S:=S))
  | u=>rw [t_u];exact TraceNormal.zero
  | v=>rw [t_v];exact TraceNormal.zero
  | t=>rw [t_square];exact TraceNormal.zero
  | zero=>simpa using (TraceNormal.zero (S:=S))
  | add h k ih ik=>rw [mul_add];exact TraceNormal.add ih ik
  | neg h ih=>rw [mul_neg];exact TraceNormal.neg ih
  | radial h ih=>rw [←mul_assoc,←q_t,mul_assoc];exact TraceNormal.radial ih

theorem traceNormal_mul{a b:A}(H:TraceNormal S a)(J:TraceNormal S b):TraceNormal S (a*b):=by
  induction H with
  | one=>simpa using J
  | u=>exact u_mul_normal S J
  | v=>exact v_mul_normal S J
  | t=>exact t_mul_normal S J
  | zero=>simpa using (TraceNormal.zero (S:=S))
  | add h k ih ik=>rw [add_mul];exact TraceNormal.add ih ik
  | neg h ih=>rw [neg_mul];exact TraceNormal.neg ih
  | radial h ih=>rw [mul_assoc];exact TraceNormal.radial ih

lemma trace_diag_mul(a:A)(M:Matrix2 A):trace (diagOp a*M)=a*trace M:=by
  unfold trace diagOp
  simp only [diag,Matrix.diagonal_mul,Finset.mul_sum]

lemma trace_one_normal:TraceNormal S (trace (1:Matrix2 A)):=by
  simpa [trace,diag,Fin.sum_univ_two] using traceNormal_natMul S TraceNormal.one 2

lemma trace_w_normal:TraceNormal S (wOp S+wOp S):=by
  rw [w_t]
  exact TraceNormal.add (traceNormal_natMul S TraceNormal.t 3) (traceNormal_natMul S TraceNormal.t 3)

lemma trace_ordered_normal(a:Bool)(j:Fin 4):TraceNormal S (trace (orderedMat S a j)):=by
  cases a <;>fin_cases j
  · exact trace_one_normal S
  · change TraceNormal S (trace (fermionMat S))
    rw [trace_fermion_zero];exact TraceNormal.zero
  · change TraceNormal S (trace (fermionMat S*fermionMat S))
    rw [trace_fermion_square_zero];exact TraceNormal.zero
  · change TraceNormal S (trace (fermionMat S*(fermionMat S*fermionMat S)))
    rw [actual_trace_w];exact trace_w_normal S
  · change TraceNormal S (trace (bosonMat S*1))
    rw [mul_one,trace_boson_zero];exact TraceNormal.zero
  · change TraceNormal S (trace (bosonMat S*fermionMat S))
    rw [actual_trace_u];exact TraceNormal.u
  · change TraceNormal S (trace (bosonMat S*(fermionMat S*fermionMat S)))
    rw [actual_trace_v];exact TraceNormal.v
  · change TraceNormal S (trace (bosonMat S*(fermionMat S*(fermionMat S*fermionMat S))))
    rw [actual_trace_z_psi3];exact TraceNormal.zero

theorem actual_trace_normal{M:Matrix2 A}(H:MatNormal S M):TraceNormal S (trace M):=by
  induction H with
  | base a j=>exact trace_ordered_normal S a j
  | zero=>rw [trace_zero];exact TraceNormal.zero
  | add h k ih ik=>rw [trace_add];exact TraceNormal.add ih ik
  | neg h ih=>rw [trace_neg];exact TraceNormal.neg ih
  | radial h ih=>rw [qM,trace_diag_mul];exact TraceNormal.radial ih
  | oddPrefix h ih=>rw [uM,trace_diag_mul];exact u_mul_normal S ih

def multiTrace:List (List Bool)→A
  | []=>1
  | w::ws=>trace (wordMat S w)*multiTrace ws

theorem actual_multitrace_normal(ws:List (List Bool)):TraceNormal S (multiTrace S ws):=by
  induction ws with
  | nil=>exact TraceNormal.one
  | cons w ws ih=>exact traceNormal_mul S (actual_trace_normal S (actual_all_words_normal S w)) ih

#print axioms traceNormal_mul
#print axioms actual_trace_normal
#print axioms actual_multitrace_normal
end AdS5CFT4.SUSY.CompactTrace
