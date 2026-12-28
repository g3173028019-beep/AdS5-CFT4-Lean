import AdS5CFT4.Gauge.JanusTTGeometry
/-! Genuine original external flat-fiber Ricci component as
a two-dimensional directional divergence and connection products.
No 10d full field equation or fitted spin-two PDE is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTT
open Real Matrix Filter Finset Set
open scoped Topology Matrix BigOperators

def baseInv(A:ℝ→ℝ)(t r:ℝ)(a:Fin 2):ℝ:=(base (A t) r a)⁻¹
def upper(A:ℝ→ℝ)(F:Fiber)(a:Fin 2)(t r:ℝ)(i:Fin 3):ℝ:=
  -baseInv A t r a*fib F t r i*fpart F a t r i

theorem upper_base_mixed(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(k a:Fin 2)(i:Fin 3):
    conn A F t r (.inl k) (.inl a) (.inr i)=0:=by
  rw [conn_pick]
  simp [coordD,part_offdiag A F t r a Sum.inl_ne_inr,
    part_offdiag A F t r k Sum.inl_ne_inr]

theorem base_trace_entry(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(a b:Fin 2):
    conn A F t r (.inl b) (.inl b) (.inl a)=
      baseInv A t r b/2*part a (fun t r=>base (A t) r b) t r:=by
  rw [conn_pick]
  simp only [coordD,Sum.elim_inl,gDiag,baseInv,metric,Sum.inl.injEq,ite_true]
  ring

theorem base_trace(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(rp:0<r)(hA:DifferentiableAt ℝ A t)(a:Fin 2):
    (∑b:Fin 2,conn A F t r (.inl b) (.inl b) (.inl a))=
      ![deriv A t,-1/r] a:=by
  simp_rw [base_trace_entry]
  fin_cases a
  · rw [Fin.sum_univ_two]
    have J:HasDerivAt (fun x=>exp (2*A x)/r^2) (2*deriv A t*exp (2*A t)/r^2) t:=by
      apply (((hA.hasDerivAt.const_mul 2).exp).div_const (r^2)).congr_deriv
      ring
    change 1⁻¹/2*deriv (fun _ :ℝ=> (1:ℝ)) t+
      (exp (2*A t)/r^2)⁻¹/2*deriv (fun x=>exp (2*A x)/r^2) t=deriv A t
    rw [J.deriv];simp
    field_simp [(exp_pos _).ne',rp.ne']
  · rw [Fin.sum_univ_two]
    have J:HasDerivAt (fun x=>exp (2*A t)/x^2) (-2*exp (2*A t)/r^3) r:=by
      apply ((hasDerivAt_const r (exp (2*A t))).div (hasDerivAt_pow 2 r) (pow_ne_zero _ rp.ne')).congr_deriv
      push_cast
      simp
      field_simp [rp.ne'] <;>ring
    change 1⁻¹/2*deriv (fun _ :ℝ=> (1:ℝ)) r+
      (exp (2*A t)/r^2)⁻¹/2*deriv (fun x=>exp (2*A t)/x^2) r= -1/r
    rw [J.deriv];simp
    field_simp [(exp_pos _).ne',rp.ne'] <;>ring
theorem total_conn_trace(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(hF:reg F t r)(rp:0<r)(hA:DifferentiableAt ℝ A t)(a:Fin 2):
    (∑k:Ix,conn A F t r k k (.inl a))=![deriv A t,-1/r] a+∑j:Fin 3,fpart F a t r j:=by
  rw [Fintype.sum_sum_type,base_trace A F t r rp hA a]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [conn_symm A F t r (.inr j) (.inr j) (.inl a),upper_fib_base A F t r hF]
  simp

def fiberRicci(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(i:Fin 3):ℝ:=
  (∑k:Ix,(coordD k (fun t r=>conn A F t r k (.inr i) (.inr i)) t r-
    coordD (.inr i) (fun t r=>conn A F t r k (.inr i) k) t r))+
  (∑l:Ix,(∑k:Ix,conn A F t r k k l)*conn A F t r l (.inr i) (.inr i))-
  (∑k:Ix,∑l:Ix,conn A F t r k (.inr i) l*conn A F t r l (.inr i) k)

theorem actual_upper_deriv(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(rp:0<r)
    (hF:∀t r,0 < r → reg F t r)(a:Fin 2)(i:Fin 3):
    part a (fun t r=>conn A F t r (.inl a) (.inr i) (.inr i)) t r=
      part a (fun t r=>upper A F a t r i) t r:=by
  fin_cases a
  · have E:(fun t=>conn A F t r (.inl 0) (.inr i) (.inr i))=fun t=>upper A F 0 t r i:=by
      funext s;rw [upper_base_fib A F s r (hF s r rp)];simp [upper,baseInv]
    change deriv (fun t=>conn A F t r (.inl 0) (.inr i) (.inr i)) t=_
    rw [E];rfl
  · have E:(fun r=>conn A F t r (.inl 1) (.inr i) (.inr i))=ᶠ[𝓝 r]fun r=>upper A F 1 t r i:=by
      filter_upwards [Ioi_mem_nhds rp] with s sp
      rw [upper_base_fib A F t s (hF t s sp)];simp [upper,baseInv]
    exact E.deriv_eq

theorem gamma_product_sum(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(hF:reg F t r)(i:Fin 3):
    (∑k:Ix,∑l:Ix,conn A F t r k (.inr i) l*conn A F t r l (.inr i) k)=
      ∑a:Fin 2,2*upper A F a t r i*fpart F a t r i:=by
  have B(k a:Fin 2):conn A F t r (.inl k) (.inr i) (.inl a)=0:=by
    rw [conn_symm A F t r (.inl k) (.inr i) (.inl a),upper_base_mixed]
  have T(a:Fin 2)(j:Fin 3):conn A F t r (.inr j) (.inr i) (.inl a)=if j=i then fpart F a t r j else 0:=by
    rw [conn_symm A F t r (.inr j) (.inr i) (.inl a),upper_fib_base A F t r hF]
  have U(a:Fin 2)(j:Fin 3):conn A F t r (.inl a) (.inr i) (.inr j)=if i=j then upper A F a t r i else 0:=by
    rw [upper_base_fib A F t r hF];rfl
  simp_rw [Fintype.sum_sum_type,B,T,U,upper_fib_fib]
  simp only [zero_mul,mul_zero,sum_const_zero,zero_add,add_zero]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun k:Fin 3=>fun l:Fin 2=>(if k=i then fpart F l t r k else 0)*(if i=k then upper A F l t r i else 0))]
  rw [←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [ite_mul,mul_ite]
  simp [eq_comm,Finset.sum_ite_eq']
  ring

theorem original_fiber_ricci(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(rp:0<r)
    (hF:∀t r,0 < r → reg F t r)(hA:DifferentiableAt ℝ A t)(i:Fin 3):
    fiberRicci A F t r i=
      ∑a:Fin 2,(part a (fun t r=>upper A F a t r i) t r+
      (![deriv A t,-1/r] a+∑j:Fin 3,fpart F a t r j)*upper A F a t r i-
      2*upper A F a t r i*fpart F a t r i):=by
  unfold fiberRicci
  rw [gamma_product_sum A F t r (hF t r rp)]
  simp only [coordD,Sum.elim_inr,sub_zero]
  have T(a:Fin 2):(∑k:Fin 2,conn A F t r (.inl k) (.inl k) (.inl a))+
      (∑k:Fin 3,conn A F t r (.inr k) (.inr k) (.inl a))=
      ![deriv A t,-1/r] a+∑j:Fin 3,fpart F a t r j:=by
    simpa only [Fintype.sum_sum_type] using total_conn_trace A F t r (hF t r rp) rp hA a
  simp_rw [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,actual_upper_deriv A F t r rp hF,
    T,upper_base_fib A F t r (hF t r rp),
    upper_fib_fib]
  simp only [ite_true,mul_zero,sum_const_zero,add_zero]
  simp only [upper,baseInv,Finset.sum_sub_distrib,Finset.sum_add_distrib]

#print axioms base_trace
#print axioms gamma_product_sum
#print axioms original_fiber_ricci
end AdS5CFT4.Gauge.JanusTT
