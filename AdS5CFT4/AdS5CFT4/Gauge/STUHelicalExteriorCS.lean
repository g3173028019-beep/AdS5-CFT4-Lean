import AdS5CFT4.Gauge.STUHelicalExteriorAction
/-! The true spatial derivative of the helical plane gives
curl A_i=k A_i. Original STU equations in the orientation
d(Z_i *F_i)+F_j∧F_k=0 (consistent truncation input) give the
distinct cross terms, not three independent diagonal CS terms.
E_i denotes orthonormal F_tr; coordinate electric is c E_i.
Simultaneous orientation reversal exchanges the sign of k. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real
def Ay(a k x:ℝ):ℝ:=a*cos (k*x)
def Az(a k x:ℝ):ℝ:= -a*sin (k*x)
theorem plane_jets(a k x:ℝ):
    HasDerivAt (Ay a k) (-k*a*sin (k*x)) x ∧
    HasDerivAt (Az a k) (-k*a*cos (k*x)) x:=by
  refine ⟨?_,?_⟩
  · apply (((hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul a).congr_deriv
    simp;ring
  · apply (((hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul (-a)).congr_deriv
    simp;ring
theorem physical_curl(a k x:ℝ):-deriv (Az a k) x=k*Ay a k x ∧ deriv (Ay a k) x=k*Az a k x:=by
  rw [(plane_jets a k x).1.deriv,(plane_jets a k x).2.deriv]
  unfold Ay Az
  constructor <;>ring
def eMix(D:Data)(i j:Fin 3):ℝ:=
  if i=j then 0 else D.E (if i=0 then (if j=1 then 2 else 1) else
    if i=1 then (if j=0 then 2 else 0) else (if j=0 then 1 else 0))
theorem mix_symm(D:Data)(i j:Fin 3):eMix D i j=eMix D j i:=by
  fin_cases i <;>fin_cases j <;>rfl
def csWork(D:Data)(k:ℝ)(a:V):ℝ:=D.c*k*(D.E 2*(a 0*a 1)+D.E 1*(a 0*a 2)+D.E 0*(a 1*a 2))
def csSource(D:Data)(k:ℝ)(a:V)(i:Fin 3):ℝ:=D.c*k*∑j:Fin 3,eMix D i j*a j
theorem source_expanded(D:Data)(k:ℝ)(a:V):
    csSource D k a 0=D.c*k*(D.E 2*a 1+D.E 1*a 2) ∧
    csSource D k a 1=D.c*k*(D.E 2*a 0+D.E 0*a 2) ∧
    csSource D k a 2=D.c*k*(D.E 1*a 0+D.E 0*a 1):=by
  norm_num [csSource,eMix,Fin.sum_univ_three]
theorem physical_cross_y(D:Data)(k x:ℝ)(a:V):
    -(D.c*D.E 2)*deriv (Az (a 1) k) x-(D.c*D.E 1)*deriv (Az (a 2) k) x
        = csSource D k a 0*cos (k*x) ∧
    -(D.c*D.E 2)*deriv (Az (a 0) k) x-(D.c*D.E 0)*deriv (Az (a 2) k) x
        = csSource D k a 1*cos (k*x) ∧
    -(D.c*D.E 1)*deriv (Az (a 0) k) x-(D.c*D.E 0)*deriv (Az (a 1) k) x
        = csSource D k a 2*cos (k*x):=by
  simp [(plane_jets (a 0) k x).2.deriv,(plane_jets (a 1) k x).2.deriv,
    (plane_jets (a 2) k x).2.deriv,(source_expanded D k a).1,(source_expanded D k a).2.1,
    (source_expanded D k a).2.2]
  exact ⟨by ring,by ring,by ring⟩
theorem cs_jet(D:Data)(k:ℝ)(a v:V):
    HasDerivAt (fun ε:ℝ=>csWork D k (fun i=>a i+ε*v i))
      (∑i:Fin 3,csSource D k a i*v i) 0:=by
  have J(i:Fin 3):HasDerivAt (fun ε:ℝ=>a i+ε*v i) (v i) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (a i)
  unfold csWork
  apply (((((J 0).fun_mul (J 1)).const_mul (D.E 2)).add
    (((J 0).fun_mul (J 2)).const_mul (D.E 1))).add
    (((J 1).fun_mul (J 2)).const_mul (D.E 0))).const_mul (D.c*k)|>.congr_deriv
  simp only [Fin.sum_univ_three, (source_expanded D k a).1,(source_expanded D k a).2.1,
    (source_expanded D k a).2.2,zero_mul,add_zero]
  ring
#print axioms physical_cross_y
#print axioms cs_jet
end AdS5CFT4.Gauge.STUHelicalExterior
