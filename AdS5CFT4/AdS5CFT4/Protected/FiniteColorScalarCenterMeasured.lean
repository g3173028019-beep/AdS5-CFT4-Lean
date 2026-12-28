import AdS5CFT4.Protected.FiniteColorCenterRepeatedSpan
import AdS5CFT4.Protected.L5TracefreeAdjoint
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open MvPolynomial Finset
open AdS5CFT4.SUSY.FullMixed (Label)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sub_left inner_sub_right)
open scoped Classical BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]{N K n:ℕ}
lemma actual_literal_all_center(N:ℕ):literalCenterSet N (univ:Finset F)=HoloTrace.center (F:=F) N:=by
 apply MvPolynomial.algHom_ext;intro e
 simp [literalCenterSet,HoloTrace.center,centerDiagonal,HoloTrace.single_obs]
lemma actual_Holo_center_idem(hN:0<N)(A:PolyF F N):HoloTrace.center N (HoloTrace.center N A)=HoloTrace.center N A:=(HoloTrace.actual_center_eq hN.ne' _ _).2 (HoloTrace.mk_center A)
theorem actual_center_norm_contraction(hN:0<N)(A:PolyF F N):
 (Gaussian.inner (HoloTrace.center N A) (HoloTrace.center N A)).re≤(Gaussian.inner A A).re:=by
 have P:=AdS5CFT4.Perturbative.HolomorphicFterm.gaussian_nonneg (A-HoloTrace.center N A)
 have R:Gaussian.inner (A-HoloTrace.center N A) (A-HoloTrace.center N A)=Gaussian.inner A A-Gaussian.inner (HoloTrace.center N A) (HoloTrace.center N A):=by
   rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,HoloTrace.actual_center_left hN.ne' A A,HoloTrace.actual_center_right hN.ne' A A]
   ring
 rw [R,Complex.sub_re] at P
 exact sub_nonneg.mp P
theorem actual_scalar_centered_source(hN:0<N)(a:Fin n→Label K 0)(v:P n→ℂ):
 ∃w:P n→ℂ,HoloTrace.center N (scalarBargmannRead K N (scalarFockPacket N a v))=scalarBargmannRead K N (scalarFockPacket N a w):=by
 obtain ⟨w,W⟩:=actual_repeated_center_packet hN (scalarFlavor∘a) v
 refine ⟨w,?_⟩
 simp only [actual_scalar_bargmann_packet,←actual_literal_all_center]
 exact W
#print axioms actual_literal_all_center
#print axioms actual_center_norm_contraction
#print axioms actual_scalar_centered_source
end AdS5CFT4.Protected.MultiFlavorJM
