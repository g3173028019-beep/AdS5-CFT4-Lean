import AdS5CFT4.Protected.FiniteColorScalarCenterMeasured
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open MvPolynomial
open AdS5CFT4.SUSY.FullMixed (Label gram gram_positive)
open scoped Classical BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]{N K m:ℕ}
theorem actual_center_Hhol_commute(hN:0<N)(A:PolyF F N):
 AdS5CFT4.Perturbative.HolomorphicFterm.H (HoloTrace.center N A)=HoloTrace.center N (AdS5CFT4.Perturbative.HolomorphicFterm.H A):=by
 let C0:=HoloTrace.center (F:=F) N
 let D:=AdS5CFT4.Perturbative.HolomorphicFterm.H (F:=F) (ι:=Fin N)
 have S (B:PolyF F N):Gaussian.inner (D (C0 A)) B=Gaussian.inner (C0 (D A)) B:=by
   calc
    _=Gaussian.inner (C0 A) (D B):=AdS5CFT4.Perturbative.HolomorphicFterm.actual_hermitian _ _
    _=Gaussian.inner (C0 A) (C0 (D B)):=HoloTrace.actual_center_right hN.ne' A (D B)
    _=Gaussian.inner (C0 A) (C0 (D (C0 B))):=congrArg (Gaussian.inner (C0 A)) (HoloTrace.actual_center_H hN.ne' B).symm
    _=Gaussian.inner (C0 A) (D (C0 B)):=(HoloTrace.actual_center_right hN.ne' A (D (C0 B))).symm
    _=Gaussian.inner (D (C0 A)) (C0 B):=(AdS5CFT4.Perturbative.HolomorphicFterm.actual_hermitian _ _).symm
    _=Gaussian.inner (C0 (D (C0 A))) (C0 B):=HoloTrace.actual_center_left hN.ne' (D (C0 A)) B
    _=Gaussian.inner (C0 (D (C0 A))) B:=(HoloTrace.actual_center_right hN.ne' (D (C0 A)) B).symm
    _=_:=by exact congrArg (fun z=>Gaussian.inner z B) (HoloTrace.actual_center_H hN.ne' A)
 have Z:Gaussian.inner (D (C0 A)-C0 (D A)) (D (C0 A)-C0 (D A))=0:=by rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,S,sub_self]
 exact sub_eq_zero.mp ((Gaussian.inner_self_zero_iff _).mp Z)
lemma actual_scalar_read_packet_eq(a:Fin (m+2)→Label K 0)(v w:P (m+2)→ℂ)(X:scalarBargmannRead K N (scalarFockPacket N a v)=scalarBargmannRead K N (scalarFockPacket N a w)):
 scalarFockPacket N a v=scalarFockPacket N a w:=by
 by_contra J
 have P:=gram_positive (scalarFockPacket N a v-scalarFockPacket N a w) (sub_ne_zero.mpr J)
 have G:=actual_scalar_bargmann_gram (N:=N) a (v-w) (v-w)
 rw [scalar_fock_sub,map_sub,X,sub_self] at G
 have Z:Gaussian.inner (0:ScalarPoly K N) 0=0:=by simp [Gaussian.inner_coeff]
 rw [Z] at G
 rw [←G,Complex.zero_re] at P
 exact (lt_irrefl 0) P
#print axioms actual_center_Hhol_commute
#print axioms actual_scalar_read_packet_eq
end AdS5CFT4.Protected.MultiFlavorJM
