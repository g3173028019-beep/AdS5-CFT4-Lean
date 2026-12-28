import AdS5CFT4.Protected.JanusDilatonMetric
/-! Literal five-dimensional diagonal, volume-preserving spatial shear
of the curved AdS4-sliced Janus. The base coordinates are (u,z);
spectator fibers are (t,x,y), with Lorentzian sign on t. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTT
open Real Matrix Finset
open scoped BigOperators Topology
abbrev Ix:=Fin 2⊕Fin 3
abbrev Fiber:=ℝ→ℝ→Fin 3→ℝ
abbrev Field:=ℝ→ℝ→ℝ
def scale(A z:ℝ):ℝ:=exp (2*A)/z^2
def base(A z:ℝ)(a:Fin 2):ℝ:=![1,scale A z] a
def sg(i:Fin 3):ℝ:=![-1,1,1] i
def fib(F:Fiber)(u z:ℝ)(i:Fin 3):ℝ:=sg i*exp (2*F u z i)
def gDiag(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(i:Ix):ℝ:=
  Sum.elim (base (A u) z) (fib F u z) i
def metric(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(i j:Ix):ℝ:=
  if i=j then gDiag A F u z i else 0
def inverse(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(i j:Ix):ℝ:=
  if i=j then (gDiag A F u z i)⁻¹ else 0
def part(a:Fin 2)(f:Field)(u z:ℝ):ℝ:=
  ![deriv (fun s=>f s z) u,deriv (f u) z] a
def coordD(i:Ix)(f:Field)(u z:ℝ):ℝ:=Sum.elim (fun a=>part a f u z) (fun _=>0) i
def fpart(F:Fiber)(a:Fin 2)(u z:ℝ)(i:Fin 3):ℝ:=part a (fun u z=>F u z i) u z
def reg(F:Fiber)(u z:ℝ):Prop:=
  ∀i,DifferentiableAt ℝ (fun s=>F s z i) u ∧ DifferentiableAt ℝ (fun s=>F u s i) z
lemma fib_ne(F:Fiber)(u z:ℝ)(i:Fin 3):fib F u z i≠0:=by
  fin_cases i <;>simp [fib,sg,(exp_pos _).ne']
lemma base_ne(A z:ℝ)(hz:0<z)(a:Fin 2):base A z a≠0:=by
  fin_cases a <;>simp [base,scale,(exp_pos _).ne',hz.ne']
theorem actual_inverse(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(hz:0<z)(i j:Ix):
    ∑k:Ix,inverse A F u z i k*metric A F u z k j=if i=j then 1 else 0:=by
  by_cases h:i=j
  · subst j
    have H:gDiag A F u z i≠0:=by cases i <;>simp [gDiag,base_ne,hz,fib_ne]
    simp [inverse,metric,ite_mul,mul_ite,H]
  · simp [inverse,metric,ite_mul,mul_ite,h]
def conn(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(k i j:Ix):ℝ:=
  ∑l:Ix,inverse A F u z k l/2*
    (coordD i (fun u z=>metric A F u z l j) u z+
     coordD j (fun u z=>metric A F u z l i) u z-
     coordD l (fun u z=>metric A F u z i j) u z)
theorem conn_pick(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(k i j:Ix):
    conn A F u z k i j=(gDiag A F u z k)⁻¹/2*
    (coordD i (fun u z=>metric A F u z k j) u z+
     coordD j (fun u z=>metric A F u z k i) u z-
     coordD k (fun u z=>metric A F u z i j) u z):=by
  unfold conn inverse
  cases k <;>simp [Fintype.sum_sum_type,ite_div,ite_mul]
theorem conn_symm(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(k i j:Ix):
    conn A F u z k i j=conn A F u z k j i:=by
  rw [conn_pick,conn_pick]
  have H:(fun u z=>metric A F u z i j)=fun u z=>metric A F u z j i:=by
    funext u z;by_cases e:i=j
    · subst j;rfl
    · simp [metric,e,Ne.symm e]
  rw [H];ring
theorem actual_fiber_deriv(F:Fiber)(u z:ℝ)(h:reg F u z)(i:Fin 3)(a:Fin 2):
    part a (fun u z=>fib F u z i) u z=2*fib F u z i*fpart F a u z i:=by
  fin_cases a
  · change deriv (fun s=>sg i*exp (2*F s z i)) u=2*(sg i*exp (2*F u z i))*deriv (fun s=>F s z i) u
    rw [((((h i).1.hasDerivAt.const_mul 2).exp).const_mul (sg i)).deriv]
    ring
  · change deriv (fun s=>sg i*exp (2*F u s i)) z=2*(sg i*exp (2*F u z i))*deriv (fun s=>F u s i) z
    rw [((((h i).2.hasDerivAt.const_mul 2).exp).const_mul (sg i)).deriv]
    ring
theorem part_offdiag(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(a:Fin 2){i j:Ix}(e:i≠j):
    part a (fun u z=>metric A F u z i j) u z=0:=by
  fin_cases a <;>simp [part,metric,e]
theorem upper_base_fib(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(h:reg F u z)(a:Fin 2)(i j:Fin 3):
    conn A F u z (.inl a) (.inr i) (.inr j)=
      if i=j then -(base (A u) z a)⁻¹*fib F u z i*fpart F a u z i else 0:=by
  rw [conn_pick]
  by_cases e:i=j
  · subst j
    simp only [gDiag,Sum.elim_inl,coordD,Sum.elim_inr,zero_add,zero_sub,metric,if_pos rfl,Sum.elim_inr]
    simp only [ite_true]
    rw [actual_fiber_deriv F u z h];ring
  · simp only [gDiag,Sum.elim_inl,coordD,Sum.elim_inr,zero_add,zero_sub,if_neg e,Sum.inr.injEq]
    rw [part_offdiag A F u z a (by simpa using e)];ring
theorem upper_fib_base(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(h:reg F u z)(i j:Fin 3)(a:Fin 2):
    conn A F u z (.inr i) (.inl a) (.inr j)=if i=j then fpart F a u z i else 0:=by
  rw [conn_pick]
  by_cases e:i=j
  · subst j
    simp only [gDiag,Sum.elim_inr,coordD,Sum.elim_inl,add_zero,sub_zero,metric,if_pos rfl,Sum.elim_inr]
    simp only [ite_true]
    rw [actual_fiber_deriv F u z h]
    field_simp [fib_ne]
  · simp only [gDiag,Sum.elim_inr,coordD,Sum.elim_inl,add_zero,sub_zero,if_neg e]
    rw [part_offdiag A F u z a (by simpa using e)];ring
theorem upper_fib_fib(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(k i j:Fin 3):
    conn A F u z (.inr k) (.inr i) (.inr j)=0:=by
  simp [conn_pick,coordD]
theorem upper_fib_two_base(A:ℝ→ℝ)(F:Fiber)(u z:ℝ)(i:Fin 3)(a b:Fin 2):
    conn A F u z (.inr i) (.inl a) (.inl b)=0:=by
  rw [conn_pick]
  simp [coordD,part_offdiag A F u z a Sum.inr_ne_inl,part_offdiag A F u z b Sum.inr_ne_inl]
#print axioms actual_inverse
#print axioms actual_fiber_deriv
#print axioms upper_base_fib
#print axioms upper_fib_base
end AdS5CFT4.Gauge.JanusTT
