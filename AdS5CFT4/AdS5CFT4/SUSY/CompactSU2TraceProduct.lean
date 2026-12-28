import AdS5CFT4.SUSY.CompactMixedTraceGeneric

/-! Exact closed multiplication table of the four
finite-rank trace generators. All odd products obey
the actual exterior signs and nilpotence. -/
namespace AdS5CFT4.SUSY.CompactTrace
open Matrix BigOperators
variable {A:Type*}[Ring A](S:Six A)

macro "trace_product_sort" s:term : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [two_mul,one_mul,mul_one,mul_assoc,add_mul,mul_add,sub_mul,mul_sub,mul_neg,neg_mul,neg_neg,
      zero_mul,mul_zero,add_zero,zero_add,sub_self,sub_zero,zero_sub,
      fb_swap $s,fb_swap_tail $s,
      ($s).bb_comm 1 0,($s).bb_comm 2 0,($s).bb_comm 2 1,
      b_swap_tail $s 1 0,b_swap_tail $s 2 0,b_swap_tail $s 2 1,
      ($s).ff_sq,f_sq_tail $s,($s).ff_swap 1 0,($s).ff_swap 2 0,($s).ff_swap 2 1,
      f_swap_tail $s 1 0,f_swap_tail $s 2 0,f_swap_tail $s 2 1] <;> (first | abel | noncomm_ring)))

lemma q_bb(i:Fin 3):qOp S*S.b i=S.b i*qOp S:=by
  fin_cases i
  · change qOp S*S.b 0=S.b 0*qOp S
    unfold qOp
    trace_product_sort S
  · change qOp S*S.b 1=S.b 1*qOp S
    unfold qOp
    trace_product_sort S
  · change qOp S*S.b 2=S.b 2*qOp S
    unfold qOp
    trace_product_sort S

lemma q_ff(i:Fin 3):qOp S*S.f i=S.f i*qOp S:=by
  fin_cases i <;>unfold qOp <;>
  trace_product_sort S

lemma u_bb(i:Fin 3):uOp S*S.b i=S.b i*uOp S:=by
  fin_cases i
  · change uOp S*S.b 0=S.b 0*uOp S
    unfold uOp
    trace_product_sort S
  · change uOp S*S.b 1=S.b 1*uOp S
    unfold uOp
    trace_product_sort S
  · change uOp S*S.b 2=S.b 2*uOp S
    unfold uOp
    trace_product_sort S

lemma u_ff(i:Fin 3):uOp S*S.f i= -(S.f i*uOp S):=by
  fin_cases i
  · change uOp S*S.f 0=-(S.f 0*uOp S)
    unfold uOp
    trace_product_sort S
  · change uOp S*S.f 1=-(S.f 1*uOp S)
    unfold uOp
    trace_product_sort S
  · change uOp S*S.f 2=-(S.f 2*uOp S)
    unfold uOp
    trace_product_sort S

lemma q_u:qOp S*uOp S=uOp S*qOp S:=by
  unfold qOp uOp <;>
  trace_product_sort S

lemma q_v:qOp S*vOp S=vOp S*qOp S:=by
  unfold qOp vOp <;>
  trace_product_sort S

lemma q_t:qOp S*tOp S=tOp S*qOp S:=by
  unfold qOp tOp <;>
  trace_product_sort S

lemma u_square:uOp S*uOp S=0:=by
  unfold uOp <;>
  trace_product_sort S

lemma v_square:vOp S*vOp S=0:=by
  unfold vOp <;>
  trace_product_sort S

lemma t_square:tOp S*tOp S=0:=by
  unfold tOp <;>
  trace_product_sort S

lemma u_v:uOp S*vOp S=4*(qOp S*tOp S):=by
  unfold uOp vOp qOp tOp <;>
  trace_product_sort S
  norm_num [nsmul_eq_mul,zsmul_eq_mul]

lemma v_u:vOp S*uOp S=4*(qOp S*tOp S):=by
  unfold uOp vOp qOp tOp <;>
  trace_product_sort S
  norm_num [nsmul_eq_mul,zsmul_eq_mul]

lemma u_t:uOp S*tOp S=0:=by
  unfold uOp tOp <;>
  trace_product_sort S

lemma t_u:tOp S*uOp S=0:=by
  unfold uOp tOp <;>
  trace_product_sort S

lemma v_t:vOp S*tOp S=0:=by
  unfold vOp tOp <;>
  trace_product_sort S

lemma t_v:tOp S*vOp S=0:=by
  unfold vOp tOp <;>
  trace_product_sort S

lemma w_t:wOp S=3*tOp S:=by
  unfold wOp tOp <;>
  trace_product_sort S
  norm_num [nsmul_eq_mul,zsmul_eq_mul]

#print axioms u_v
#print axioms v_square
#print axioms t_square
end AdS5CFT4.SUSY.CompactTrace
