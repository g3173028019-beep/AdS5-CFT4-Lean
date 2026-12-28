import AdS5CFT4.Protected.GlobalCoulombGauss
/-! Actual finite polynomial electrostatic potential, normalizable
Dirichlet boundary value zero and smooth radial origin (x=sin²ρ).
The true Maxwell displacement derivative follows independently
from the original metric/charge constraint. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoulomb
open Real Finset

def electricShape(n:ℕ)(x:ℝ):ℝ:=∑ j∈range (n+1),((j:ℝ)+1)*(1-x)^j

theorem second_origin_factor(n:ℕ)(x:ℝ):regular n x=x*electricShape n x:=by
 induction n with
 | zero=>norm_num [regular,electricShape]
 | succ n ih=>
   unfold regular electricShape at ih ⊢
   have A:(∑ j∈range (n+1+1),(1-x)^j)=(∑ j∈range (n+1),(1-x)^j)+(1-x)^(n+1):=
     sum_range_succ _ _
   have B:(∑ j∈range (n+1+1),((j:ℝ)+1)*(1-x)^j)=
      (∑ j∈range (n+1),((j:ℝ)+1)*(1-x)^j)+((n:ℝ)+1+1)*(1-x)^(n+1):=by
     rw [sum_range_succ];push_cast;ring
   rw [A,B,pow_succ (1-x) (n+1)]
   push_cast
   linear_combination ih

theorem actual_regular_field{L c Q:ℝ}(hL:0<L)(n:ℕ){x:ℝ}(hx:x≠0):
 field L c Q n x=(c*Q/(2*angularArea*L))*electricShape n x:=by
 rw [field,←origin_regular,second_origin_factor]
 field_simp [hx,hL.ne',area_pos.ne'] <;> ring

def potential(L c Q:ℝ)(n:ℕ)(x:ℝ):ℝ:=
 -(c*Q/(2*angularArea*L))*(∑ j∈range (n+1),(1-x)^(j+1))

lemma potential_derivative(L c Q:ℝ)(n:ℕ)(x:ℝ):
 HasDerivAt (potential L c Q n) ((c*Q/(2*angularArea*L))*electricShape n x) x:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by
   convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
 have E(j:ℕ):HasDerivAt (fun t:ℝ=>(1-t)^(j+1)) (-(((j:ℝ)+1)*(1-x)^j)) x:=by
   convert D.pow (j+1) using 1 <;> first | rfl | simp
 have S:=HasDerivAt.fun_sum (u:=range (n+1)) (fun j _=>E j)
 have H:=S.const_mul (-(c*Q/(2*angularArea*L)))
 convert H using 1
 · rfl
 · rw [Finset.sum_neg_distrib];unfold electricShape;ring

theorem actual_potential(L c Q:ℝ)(hL:0<L)(n:ℕ){x:ℝ}(hx:0<x):
 HasDerivAt (potential L c Q n) (field L c Q n x) x:=by
 rw [actual_regular_field hL n hx.ne']
 exact potential_derivative L c Q n x

theorem source_free_boundary(L c Q:ℝ)(n:ℕ):potential L c Q n 1=0:=by
 simp [potential]

theorem smooth_origin(L c Q:ℝ)(n:ℕ):Differentiable ℝ (potential L c Q n):=
 fun x=>(potential_derivative L c Q n x).differentiableAt

#print axioms actual_potential
#print axioms source_free_boundary
#print axioms smooth_origin
end AdS5CFT4.Protected.GlobalCoulomb
