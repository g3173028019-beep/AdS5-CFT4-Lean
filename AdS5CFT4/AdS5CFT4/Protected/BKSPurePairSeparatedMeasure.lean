import AdS5CFT4.Protected.BPSProductRayleighNorm
import AdS5CFT4.Protected.BKSDirichletMeasuredSign
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial MeasureTheory
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Protected.BPSProductGradient (Chart law jointChart tag state eval_state joint_inner)
open AdS5CFT4.Perturbative.BargmannTransport (gaussian_rename_isometry)
open scoped Classical ComplexConjugate BigOperators
variable {N:ℕ}
abbrev BKSOne(N:ℕ):=MvPolynomial (Ix N) ℂ
abbrev bksTag(a:Fin 2):BKSOne N→ₐ[ℂ]Poly 2 N:=tag a
lemma bksTag_X(a:Fin 2)(e:Ix N):bksTag (N:=N) a (X e)=X (a,e):=AdS5CFT4.Protected.BPSProductGradient.tag_X a e
lemma bksTag_C(a:Fin 2)(z:ℂ):bksTag (N:=N) a (C z)=C z:=by simp [bksTag,tag]
lemma bksTag_deriv(a:Fin 2)(e:Ix N)(F:BKSOne N):pderiv (a,e) (bksTag a F)=bksTag a (pderiv e F):=AdS5CFT4.Protected.BPSProductGradient.tag_same a e F
theorem actual_bks_sep01(F G H I:BKSOne N):Gaussian.inner (bksTag 0 F*bksTag 1 H) (bksTag 0 G*bksTag 1 I)=Gaussian.inner F G*Gaussian.inner H I:=by
 change Gaussian.inner (state F H) (state G I)=_
 rw [joint_inner]
 have E(z:Chart N):conj (eval (jointChart N z) (state F H))*eval (jointChart N z) (state G I)=(conj (eval z.1 F)*eval z.1 G)*(conj (eval z.2 H)*eval z.2 I):=by
   rw [eval_state,eval_state];simp only [map_mul];ring
 rw [integral_congr_ae (Filter.Eventually.of_forall E)]
 change (∫z:(Ix N→ℂ)×(Ix N→ℂ),_ ∂(Gaussian.ensemble (Ix N)).prod (Gaussian.ensemble (Ix N)))=_
 exact integral_prod_mul (fun x:Ix N→ℂ=>conj (eval x F)*eval x G) (fun y:Ix N→ℂ=>conj (eval y H)*eval y I)
lemma actual_bksTag_inner(a:Fin 2)(F G:BKSOne N):Gaussian.inner (bksTag a F) (bksTag a G)=Gaussian.inner F G:=by
 exact gaussian_rename_isometry (⟨fun e:Ix N=>(a,e),fun _ _ h=>congrArg Prod.snd h⟩:Ix N↪Coord 2 N) F G
theorem actual_bks_sep(a b:Fin 2)(h:a≠b)(F G H I:BKSOne N):Gaussian.inner (bksTag a F*bksTag b H) (bksTag a G*bksTag b I)=Gaussian.inner F G*Gaussian.inner H I:=by
 fin_cases a <;>fin_cases b
 · exact False.elim (h rfl)
 · exact actual_bks_sep01 F G H I
 · change Gaussian.inner (bksTag 1 F*bksTag 0 H) (bksTag 1 G*bksTag 0 I)=Gaussian.inner F G*Gaussian.inner H I
   rw [mul_comm (bksTag 1 F) (bksTag 0 H),mul_comm (bksTag 1 G) (bksTag 0 I),actual_bks_sep01 H I F G,mul_comm]
 · exact False.elim (h rfl)
theorem actual_bks_sep_tagged(a b:Fin 2)(h:a≠b)(F G H I:BKSOne N):Gaussian.inner (bksTag a F*bksTag b H) (bksTag a G*bksTag b I)=Gaussian.inner (bksTag a F) (bksTag a G)*Gaussian.inner (bksTag b H) (bksTag b I):=by rw [actual_bks_sep a b h,actual_bksTag_inner,actual_bksTag_inner]
#print axioms actual_bks_sep01
#print axioms actual_bks_sep_tagged
end AdS5CFT4.Protected.TwoLoopBPS
