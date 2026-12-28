import AdS5CFT4.Moduli.D3ShellShearIsrael
/-! Actual original diagonal metric connection for the worldvolume
shear polarization. Use the time/radial base (two coordinates) and
eight diagonal spectator rows (three flat spatial directions and
five round-sphere tangent directions). The sphere Gram may be
taken in a normal angular coordinate frame: the selected external
flat-fiber Ricci below needs only its radial dilation and trace,
not any intrinsic angular second derivative. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Shear
open Real Matrix Finset
open scoped Matrix BigOperators
abbrev Ix:=Fin 2⊕Fin 8
abbrev Mat:=Matrix Ix Ix ℝ
abbrev Fiber:=ℝ→ℝ→Fin 8→ℝ
abbrev Field:=ℝ→ℝ→ℝ

def base(A r:ℝ)(a:Fin 2):ℝ:= ![-exp (-2*A),exp (2*A)] a
def fib(F:Fiber)(t r:ℝ)(i:Fin 8):ℝ:=exp (2*F t r i)
def gDiag(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(i:Ix):ℝ:=
  Sum.elim (base (A r) r) (fib F t r) i
def metric(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(i j:Ix):ℝ:=
  if i=j then gDiag A F t r i else 0
def invMetric(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(i j:Ix):ℝ:=
  if i=j then (gDiag A F t r i)⁻¹ else 0

def part(a:Fin 2)(f:Field)(t r:ℝ):ℝ:=
  ![deriv (fun s=>f s r) t,deriv (f t) r] a
def coordD(i:Ix)(f:Field)(t r:ℝ):ℝ:=Sum.elim (fun a=>part a f t r) (fun _=>0) i
def fpart(F:Fiber)(a:Fin 2)(t r:ℝ)(i:Fin 8):ℝ:=part a (fun t r=>F t r i) t r
def reg(F:Fiber)(t r:ℝ):Prop:=
  ∀i,DifferentiableAt ℝ (fun s=>F s r i) t ∧ DifferentiableAt ℝ (fun s=>F t s i) r

def conn(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(k i j:Ix):ℝ:=
  ∑l:Ix,invMetric A F t r k l/2*
    (coordD i (fun t r=>metric A F t r l j) t r+
     coordD j (fun t r=>metric A F t r l i) t r-
     coordD l (fun t r=>metric A F t r i j) t r)

theorem conn_pick(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(k i j:Ix):
    conn A F t r k i j=(gDiag A F t r k)⁻¹/2*
    (coordD i (fun t r=>metric A F t r k j) t r+
     coordD j (fun t r=>metric A F t r k i) t r-
     coordD k (fun t r=>metric A F t r i j) t r):=by
  unfold conn invMetric
  cases k <;>simp [Fintype.sum_sum_type,ite_div,ite_mul]

theorem conn_symm(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(k i j:Ix):
    conn A F t r k i j=conn A F t r k j i:=by
  rw [conn_pick,conn_pick]
  have H:(fun t r=>metric A F t r i j)=fun t r=>metric A F t r j i:=by
    funext t r;by_cases e:i=j
    · subst j;rfl
    · simp [metric,e,Ne.symm e]
  rw [H];ring

theorem actual_fiber_deriv(F:Fiber)(t r:ℝ)(h:reg F t r)(i:Fin 8)(a:Fin 2):
    part a (fun t r=>fib F t r i) t r=2*fib F t r i*fpart F a t r i:=by
  fin_cases a
  · exact (((h i).1.hasDerivAt.const_mul 2).exp.deriv).trans (by simp [fib,fpart,part];ring)
  · exact (((h i).2.hasDerivAt.const_mul 2).exp.deriv).trans (by simp [fib,fpart,part];ring)

theorem part_offdiag(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(a:Fin 2){i j:Ix}(e:i≠j):
    part a (fun t r=>metric A F t r i j) t r=0:=by
  fin_cases a <;>simp [part,metric,e]

theorem upper_base_fib(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(h:reg F t r)(a:Fin 2)(i j:Fin 8):
    conn A F t r (.inl a) (.inr i) (.inr j)=
      if i=j then -(base (A r) r a)⁻¹*fib F t r i*fpart F a t r i else 0:=by
  rw [conn_pick]
  by_cases e:i=j
  · subst j
    simp only [gDiag,Sum.elim_inl,coordD,Sum.elim_inr,zero_add,zero_sub,metric,if_pos rfl,
      Sum.elim_inr]
    simp only [ite_true]
    rw [actual_fiber_deriv F t r h]
    ring
  · simp only [gDiag,Sum.elim_inl,coordD,Sum.elim_inr,zero_add,zero_sub,if_neg e,Sum.inr.injEq]
    rw [part_offdiag A F t r a (by simpa using e)]
    ring

theorem upper_fib_base(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(h:reg F t r)(i j:Fin 8)(a:Fin 2):
    conn A F t r (.inr i) (.inl a) (.inr j)=if i=j then fpart F a t r i else 0:=by
  rw [conn_pick]
  by_cases e:i=j
  · subst j
    simp only [gDiag,Sum.elim_inr,coordD,Sum.elim_inl,add_zero,sub_zero,metric,if_pos rfl,Sum.elim_inr]
    simp only [ite_true]
    rw [actual_fiber_deriv F t r h]
    field_simp [show fib F t r i≠0 by unfold fib;positivity]
  · simp only [gDiag,Sum.elim_inr,coordD,Sum.elim_inl,add_zero,sub_zero,if_neg e]
    rw [part_offdiag A F t r a (by simpa using e)]
    ring

theorem upper_fib_fib(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(k i j:Fin 8):
    conn A F t r (.inr k) (.inr i) (.inr j)=0:=by
  simp [conn_pick,coordD]

theorem upper_fib_two_base(A:ℝ→ℝ)(F:Fiber)(t r:ℝ)(i:Fin 8)(a b:Fin 2):
    conn A F t r (.inr i) (.inl a) (.inl b)=0:=by
  rw [conn_pick]
  simp [coordD,part_offdiag A F t r a Sum.inr_ne_inl,part_offdiag A F t r b Sum.inr_ne_inl]

#print axioms conn_pick
#print axioms actual_fiber_deriv
#print axioms upper_base_fib
#print axioms upper_fib_base
end AdS5CFT4.Moduli.UniformShell.Shear
