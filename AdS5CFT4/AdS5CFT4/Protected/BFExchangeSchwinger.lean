import AdS5CFT4.Protected.BFExchangeNewton
import AdS5CFT4.Protected.DerivativeContactBulk

/-! # The exchanged BF solution against the two remaining boundary sources
At four separated points the true remaining D_{2121} bulk integral exists:
the two unshifted BF legs multiply K₁K₁, bounded by (K₂+K₂)/2 as an
actual function. Its Schwinger density has weights (2,1,2,1). -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four
def exchangeDensity (a b c e:E4) (P:Point 4) :=
  P.1^(-(5:ℝ))*Kraw 2 P.1 P.2 a*Kraw 2 P.1 P.2 c*(Kraw 1 P.1 P.2 b*Kraw 1 P.1 P.2 e)
def exchangeDiagram (a b c e:E4) := ∫ P:Point 4,
  P.1^(-(5:ℝ))*Kraw 2 P.1 P.2 a*Kraw 2 P.1 P.2 c*liftedExchange P.1 P.2 b e ∂halfSpace 4

lemma exchange_reduced {a b c e:E4} (h:separated a b c e) :
    exchangeDiagram a b c e=(4*dist b e^2)⁻¹*∫ P,exchangeDensity a b c e P ∂halfSpace 4 := by
  rw [exchangeDiagram,←integral_const_mul];apply integral_congr_ae
  filter_upwards [Derivative.positive_height] with P hz
  rw [evaluate_lifted hz P.2 h.2.2.2.2.1,solution,exchangeDensity];ring

def dim222 : Data 4 := ⟨1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
lemma densityL1 {a b c e:E4} (h:separated a b c e) : Integrable (exchangeDensity a b c e) (halfSpace 4) := by
  have H:=((full_integrable dim222 h.2.1 h.2.2.2.1.symm h.1).add
    (full_integrable dim222 h.2.1 h.2.2.2.2.2 h.2.2.1)).div_const 2
  apply H.mono' (by unfold exchangeDensity Kraw;fun_prop)
  filter_upwards [Derivative.positive_height] with P hz
  have pos (D:ℝ) (u:E4):0<Kraw D P.1 P.2 u:=by unfold Kraw;positivity
  have sq (u:E4):Kraw 2 P.1 P.2 u=(Kraw 1 P.1 P.2 u)^2:=by simp [Kraw,rpow_two]
  have V:=rpow_pos_of_pos hz (-(5:ℝ))
  have I:=mul_nonneg (mul_nonneg (mul_nonneg V.le (pos 2 a).le) (pos 2 c).le) (sq_nonneg (Kraw 1 P.1 P.2 b-Kraw 1 P.1 P.2 e))
  change ‖exchangeDensity a b c e P‖ ≤ (fullDensity dim222 a c b P+fullDensity dim222 a c e P)/2
  have hp:0<exchangeDensity a b c e P:=by unfold exchangeDensity;positivity [pos 2 a,pos 2 c,pos 1 b,pos 1 e]
  rw [Real.norm_of_nonneg hp.le];unfold exchangeDensity fullDensity
  norm_num only [dim222,Data.a,Data.b,Data.c,Nat.cast_ofNat,one_add_one_eq_two,show (4:ℝ)+1=5 by norm_num]
  rw [sq b,sq e];nlinarith only [I]

def pm (A B:ℝ) (t:Pair) := aux 2 A t.1*aux 1 B t.2
def mixedJ (a b c e:E4) (P:Point 4) (t:Params) :=
  P.1*(pm (den P a) (den P b) t.1*pm (den P c) (den P e) t.2)

lemma pm_int {A B:ℝ} (hA:0<A) (hB:0<B) : (∫ t,pm A B t ∂pairs)=1/(A^2*B) := by
  unfold pm;rw [integral_prod_mul (aux _ _) (aux _ _),aux_int (by norm_num) hA,aux_int (by norm_num) hB]
  norm_num [rpow_neg_eq_inv_rpow,Real.Gamma_two,div_eq_mul_inv,mul_inv_rev,inv_pow];ring

lemma mixed_at_bulk (a b c e:E4) {P:Point 4} (hz:0<P.1) :
    (∫ t,mixedJ a b c e P t ∂rays)=exchangeDensity a b c e P := by
  have hh (u:E4):0<den P u:=by unfold den;positivity
  unfold mixedJ;rw [integral_const_mul,integral_prod_mul (pm _ _) (pm _ _),pm_int (hh a) (hh b),pm_int (hh c) (hh e)]
  have leg (D:ℝ) (u:E4):Kraw D P.1 P.2 u=(P.1/den P u)^D:=by rw [Kraw,den,add_comm]
  rw [exchangeDensity,leg,leg,leg,leg,rpow_two,rpow_two,rpow_one,rpow_one,rpow_neg hz.le,rpow_ofNat]
  field_simp [hz.ne',(hh a).ne',(hh b).ne',(hh c).ne',(hh e).ne'] <;> ring

lemma mixedJ_integrable {a b c e:E4} (h:separated a b c e) :
    Integrable (Function.uncurry (mixedJ a b c e)) ((halfSpace 4).prod rays) := by
  have m:Measurable (Function.uncurry (mixedJ a b c e)):=by unfold Function.uncurry mixedJ pm aux den;fun_prop
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [Derivative.positive_height] with P hz
    apply Integrable.of_integral_ne_zero
    change (∫ t,mixedJ a b c e P t ∂rays)≠0
    rw [mixed_at_bulk a b c e hz,exchangeDensity];unfold Kraw;positivity
  · apply (densityL1 h).congr
    filter_upwards [Derivative.positive_height] with P hz
    rw [←mixed_at_bulk a b c e hz];apply integral_congr_ae
    filter_upwards [rays_active] with t ht
    obtain ⟨h1,h2,h3,h4⟩:=ht
    change mixedJ a b c e P t=‖mixedJ a b c e P t‖
    rw [Real.norm_eq_abs,abs_of_nonneg];unfold mixedJ pm aux;positivity

end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.mixedJ_integrable
