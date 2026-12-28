import AdS5CFT4.Perturbative.StringMonodromy

/-! The double-row evolution uses the genuinely constructed ordered
transport twice, first forwards, then backwards. The second path is
the actual orientation-reversed flat connection, not a formal matrix
inverse with unproved invertibility. Reflection matrices may be
constant at distinct ends. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax.Closed
open scoped Topology
open Ordered Set
variable {A:Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def reversePair(P:Pair A)(R:ℝ):Pair A where
  a:=fun t s=>P.a t (R-s)
  b:=fun t s=> -P.b t (R-s)
  bt:=fun t s=> -P.bt t (R-s)
  as':=fun t s=> -P.as' t (R-s)
  cb:=by
    have C:Continuous (fun z:ℝ×ℝ=>(z.1,R-z.2)):=by fun_prop
    exact (P.cb.comp C).neg
  cbt:=by
    have C:Continuous (fun z:ℝ×ℝ=>(z.1,R-z.2)):=by fun_prop
    exact (P.cbt.comp C).neg
  dt:=fun t s=>(P.dt t (R-s)).neg
  ds:=by
    intro t s
    have F:=((hasDerivAt_id s).const_sub R)
    have Q:HasDerivAt (fun z=>P.a t (R-z)) ((-1:ℝ) • P.as' t (R-s)) s:=
      (P.ds t (R-s)).scomp s F
    simpa using Q
  flat:=by
    intro t s
    have H:=P.flat t (R-s)
    change -P.bt t (R-s)- -P.as' t (R-s)+
      (P.a t (R-s)* -P.b t (R-s)- -P.b t (R-s)*P.a t (R-s))=0
    linear_combination (norm := noncomm_ring) -H

def doubleRow(P Q:Pair A)(R:ℝ)(M0 MR:A)(t:ℝ):A:=
  M0*travel (reversePair Q R) t R*MR*travel P t R

/-- A boundary intertwines the two actual time components; the
double-row temporal derivative is an actual commutator. -/
theorem actual_double_row_deriv(P Q:Pair A){R:ℝ}(R0:0≤R)(M0 MR:A)
    (B0:∀t,M0*Q.a t 0=P.a t 0*M0)
    (BR:∀t,Q.a t R*MR=MR*P.a t R)(t:ℝ):
    HasDerivAt (doubleRow P Q R M0 MR)
      (doubleRow P Q R M0 MR t*P.a t 0-P.a t 0*doubleRow P Q R M0 MR t) t:=by
  have T:=evolving P t R0
  have U:=evolving (reversePair Q R) t R0
  have V:HasDerivAt (fun u=>travel (reversePair Q R) u R)
      (travel (reversePair Q R) t R*Q.a t R-Q.a t 0*travel (reversePair Q R) t R) t:=by
    have J:=transgression (reversePair Q R) t R0
    rw [J] at U
    simpa only [reversePair,sub_zero,sub_self] using U
  rw [transgression P t R0] at T
  apply (((V.const_mul M0).mul_const MR).mul T).congr_deriv
  unfold doubleRow
  have H:=B0 t
  have K:=BR t
  simp only [mul_sub,sub_mul]
  -- Replace boundary terms in the noncommuting matrix order.
  linear_combination (norm := noncomm_ring)
    -H*travel (reversePair Q R) t R*MR*travel P t R+
      M0*travel (reversePair Q R) t R*K*travel P t R

theorem double_row_power(P Q:Pair A){R:ℝ}(R0:0≤R)(M0 MR:A)
    (B0:∀t,M0*Q.a t 0=P.a t 0*M0)
    (BR:∀t,Q.a t R*MR=MR*P.a t R)(m:ℕ)(t:ℝ):
    HasDerivAt (fun u=>doubleRow P Q R M0 MR u^m)
      (doubleRow P Q R M0 MR t^m*P.a t 0-P.a t 0*doubleRow P Q R M0 MR t^m) t:=by
  induction m with
  | zero=>simpa using hasDerivAt_const t (1:A)
  | succ m I=>
    simp only [pow_succ]
    apply (I.mul (actual_double_row_deriv P Q R0 M0 MR B0 BR t)).congr_deriv
    noncomm_ring

theorem double_row_traces{F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P Q:Pair A){R:ℝ}(R0:0≤R)(M0 MR:A)
    (B0:∀t,M0*Q.a t 0=P.a t 0*M0)
    (BR:∀t,Q.a t R*MR=MR*P.a t R)
    (tr:A→L[ℝ]F)(cycle:∀X Y,tr (X*Y)=tr (Y*X))(m:ℕ)(t u:ℝ):
    tr (doubleRow P Q R M0 MR t^m)=tr (doubleRow P Q R M0 MR u^m):=by
  have H(s:ℝ):HasDerivAt (fun z=>tr (doubleRow P Q R M0 MR z^m)) 0 s:=by
    simpa only [Function.comp_def,map_sub,cycle (doubleRow P Q R M0 MR s^m),sub_self] using
      tr.hasFDerivAt.comp_hasDerivAt s (double_row_power P Q R0 M0 MR B0 BR m s)
  exact is_const_of_deriv_eq_zero (fun s=>(H s).differentiableAt) (fun s=>(H s).deriv) t u

#print axioms actual_double_row_deriv
#print axioms double_row_traces
end AdS5CFT4.Perturbative.StringLax.Closed
