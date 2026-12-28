import AdS5CFT4.Protected.FiniteColorScalarCenterCommute
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {F:Type*}[Fintype F][LinearOrder F]{N:ℕ}
lemma actual_center_raise_reverse(f:F)(A B:PolyF F N):
 Gaussian.inner (HoloTrace.cLow f A) B=Gaussian.inner A ((HoloTrace.obs [f]:PolyF F N)*B):=by
 rw [←inner_conj,←HoloTrace.actual_trace_adjoint f B A,inner_conj]
theorem actual_Hhol_center_lower(f:F)(A:PolyF F N):
 AdS5CFT4.Perturbative.HolomorphicFterm.H (HoloTrace.cLow f A)=HoloTrace.cLow f (AdS5CFT4.Perturbative.HolomorphicFterm.H A):=by
 let D:=AdS5CFT4.Perturbative.HolomorphicFterm.H (F:=F) (ι:=Fin N)
 let T:HoloTrace.P F N:=HoloTrace.obs [f]
 have S (B:PolyF F N):Gaussian.inner (D (HoloTrace.cLow f A)) B=Gaussian.inner (HoloTrace.cLow f (D A)) B:=by
   calc
    _=Gaussian.inner (HoloTrace.cLow f A) (D B):=AdS5CFT4.Perturbative.HolomorphicFterm.actual_hermitian _ _
    _=Gaussian.inner A (T*D B):=actual_center_raise_reverse f A (D B)
    _=Gaussian.inner A (D (T*B)):=by
      change Gaussian.inner A (T*D B)=Gaussian.inner A (D (T*B))
      rw [mul_comm T B]
      exact congrArg (Gaussian.inner A) (HoloTrace.actual_trace_factor B f).symm
    _=Gaussian.inner (D A) (T*B):=(AdS5CFT4.Perturbative.HolomorphicFterm.actual_hermitian _ _).symm
    _=_:=(actual_center_raise_reverse f (D A) B).symm
 have Z:Gaussian.inner (D (HoloTrace.cLow f A)-HoloTrace.cLow f (D A)) (D (HoloTrace.cLow f A)-HoloTrace.cLow f (D A))=0:=by rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,S,sub_self]
 exact sub_eq_zero.mp ((Gaussian.inner_self_zero_iff _).mp Z)
#print axioms actual_center_raise_reverse
#print axioms actual_Hhol_center_lower
end AdS5CFT4.Protected.MultiFlavorJM
