import AdS5CFT4.Protected.QuarticShortColorWard

/-! Explicit differential tensor of the true centered double
quadratic trace. This is a concrete nontrivial long-state test of
the alternating short quartic operator, not a symbolic operator
label or an assumed diagonal Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr derivative_trace mat)
open AdS5CFT4.Protected.GiantHHL.Color (linearTrace alternating)
open scoped Classical
variable {N:ℕ}

def deltaPoly(i j:Fin N):P N:=if i=j then 1 else 0

lemma trace_center_X(i j:Fin N):centerXi (i,j)=X (i,j)-C ((N:ℂ)⁻¹)*tr N 1*deltaPoly i j:=by
 rw [centerXi,Traceless.project,aeval_X,Traceless.traceCoord]
 have E:(∑i:Fin N,X (i,i):P N)=tr N 1:=(AdS5CFT4.Protected.GiantHHL.Color.linearTrace N).symm
 rw [E]
 by_cases h:i=j <;>simp [deltaPoly,h]

lemma deriv_trace_one_entry(i j:Fin N):pderiv (i,j) (tr N 1)=deltaPoly i j:=by
 simpa [pow_zero,Matrix.one_apply,deltaPoly,eq_comm] using (derivative_trace (N:=N) i j 0)
lemma derivative_deltaPoly(a b c d:Fin N):pderiv (a,b) (deltaPoly c d)=0:=by unfold deltaPoly;split <;>simp
lemma map_deltaPoly(i j:Fin N):Traceless.project N (deltaPoly i j)=deltaPoly i j:=by unfold deltaPoly;split <;>simp

lemma raw_X_derivative(a b c d:Fin N):pderiv (a,b) (X (c,d):P N)=deltaPoly a c*deltaPoly b d:=by
 by_cases h:a=c <;>by_cases k:b=d <;>simp [deltaPoly,h,k,pderiv_X,Pi.single_apply,eq_comm]

theorem true_center_X_derivative(a b c d:Fin N):
 pderiv (a,b) (centerXi (c,d))=deltaPoly a c*deltaPoly b d-C ((N:ℂ)⁻¹)*deltaPoly a b*deltaPoly c d:=by
 rw [trace_center_X,map_sub,pderiv_mul,pderiv_C_mul,derivative_deltaPoly,deriv_trace_one_entry,raw_X_derivative]
 ring

theorem true_center_trace2_derivative(hN:0<N)(a b:Fin N):pderiv (a,b) (tTrace N 2)=2*centerXi (b,a):=by
 rw [t2 hN,map_sub,d2_entry,pderiv_C_mul,pow_two,pderiv_mul,deriv_trace_one_entry,trace_center_X]
 have E:deltaPoly b a=deltaPoly a b:=by simp [deltaPoly,eq_comm]
 rw [E]
 ring

theorem true_double2_hessian(hN:0<N)(a b c d:Fin N):
 pderiv (c,b) (pderiv (a,d) (double2 N))=
 8*centerXi (d,a)*centerXi (b,c)+4*tTrace N 2*
 (deltaPoly c d*deltaPoly b a-C ((N:ℂ)⁻¹)*deltaPoly c b*deltaPoly d a):=by
 rw [double2,pderiv_mul,true_center_trace2_derivative hN]
 have E:(2*centerXi (d,a)*tTrace N 2+tTrace N 2*(2*centerXi (d,a)))=C (4:ℂ)*centerXi (d,a)*tTrace N 2:=by simp [map_ofNat];ring
 rw [E,pderiv_mul,pderiv_C_mul,true_center_X_derivative,true_center_trace2_derivative hN]
 simp [map_ofNat]
 ring

lemma project_centerXi(hN:0<N)(e:Edge N):Traceless.project N (centerXi e)=centerXi e:=
 centered_idempotent hN (X e)
lemma project_tTrace_short(hN:0<N)(k:ℕ):Traceless.project N (tTrace N k)=tTrace N k:=centered_idempotent hN (tr N k)

/-- The original color operator evaluated on the actual traceless
coordinate section, with all three independent contractions kept. -/
theorem projected_alternating_double(hN:0<N):Traceless.project N (alternating (double2 N))=
 ∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,
 centerXi (a,b)*(centerXi (c,d)*(8*centerXi (d,a)*centerXi (b,c)+4*tTrace N 2*
 (deltaPoly c d*deltaPoly b a-C ((N:ℂ)⁻¹)*deltaPoly c b*deltaPoly d a))):=by
 unfold alternating
 simp only [true_double2_hessian hN,map_sum,map_mul,map_add,map_sub,map_ofNat,project_centerXi hN,project_tTrace_short hN,map_deltaPoly]
 simp [centerXi,Traceless.project]

#print axioms true_double2_hessian
#print axioms projected_alternating_double
end AdS5CFT4.Protected.OneBridge
