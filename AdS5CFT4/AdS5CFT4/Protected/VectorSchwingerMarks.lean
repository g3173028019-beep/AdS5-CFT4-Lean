import AdS5CFT4.Protected.VectorExchangeVertex
import AdS5CFT4.Protected.BFExchangeProjective
/-! # Four signed components of the spin-one contact reduction, with positive witnesses
For each of four choices the two tagged Schwinger variables open the two
raised scalar legs. Amplitudes can be subtracted only after establishing
absolute convergence for each positive term. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange
open Real MeasureTheory Set Filter Contact Four BFExchange

def mask (b:Bool) (x:ℝ):=if b then x else 1
def tagged (h l:Bool) (A B:ℝ) (s:Pair):=(mask h s.1*aux 2 A s.1)*(mask l s.2*aux 1 B s.2)
def insertion (h l:Bool) (a b c e:E4) (P:Point 4) (t:Params):=
  dist (choice h a c) (choice l b e)^2*P.1^3*
    (tagged h l (den P a) (den P b) t.1*tagged (!h) (!l) (den P c) (den P e) t.2)
def tagM (h l:Bool) (a b c e:E4) (t:Params):=
  dist (choice h a c) (choice l b e)^2*(choice h t.1.1 t.2.1)*(choice l t.1.2 t.2.2)

private lemma single (h:Bool) {d A:ℝ} (d₀:0<d) (hA:0<A):
    (∫ t,mask h t*aux d A t ∂rayMeasure)=mask h (d/A)*(∫ t,aux d A t ∂rayMeasure):=by
  cases h <;> simp [mask,Derivative.aux_moment d₀ hA]

lemma tagged_int (h l:Bool) {A B:ℝ} (hA:0<A) (hB:0<B):
    (∫ p,tagged h l A B p ∂pairs)=mask h (2/A)*mask l (1/B)*(∫ p,pm A B p ∂pairs):=by
  unfold tagged pm;rw [integral_prod_mul (fun x=>mask h x*aux 2 A x) (fun x=>mask l x*aux 1 B x),
    integral_prod_mul (aux 2 A) (aux 1 B),single _ (by norm_num) hA,single _ (by norm_num) hB];ring

lemma insert_at_bulk (h l:Bool) (a b c e:E4) {P:Point 4} (hz:0<P.1):
    (∫ t,insertion h l a b c e P t ∂rays)=2*term h l a b c e P := by
  have H:=mixed_at_bulk a b c e hz
  have q (x:E4):0<den P x:=by unfold den;positivity
  unfold mixedJ at H
  rw [integral_const_mul,integral_prod_mul (pm _ _) (pm _ _)] at H
  unfold insertion;rw [integral_const_mul,integral_prod_mul (tagged h l _ _) (tagged (!h) (!l) _ _),
    tagged_int _ _ (q a) (q b),tagged_int _ _ (q c) (q e)]
  unfold term Derivative.eta;rw [←H]
  cases h <;> cases l <;> simp [mask,choice] <;> ring

lemma joint_L1 (h l:Bool) {a b c e:E4} (hs:separated a b c e):
    Integrable (Function.uncurry (insertion h l a b c e)) ((halfSpace 4).prod rays):=by
  have hm:Measurable (Function.uncurry (insertion h l a b c e)):=by
    cases h <;> cases l <;> unfold Function.uncurry insertion tagged mask choice aux den <;> simp <;> fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  have pos {P:Point 4} (hz:0<P.1):0<term h l a b c e P:=by
    have H:choice h a c≠choice l b e:=by cases h <;> cases l <;> simp [choice,hs.1,hs.2.2.1,hs.2.2.2.1.symm,hs.2.2.2.2.2]
    have e:=Derivative.eta_pos H hz
    unfold term exchangeDensity Kraw;positivity
  constructor
  · filter_upwards [Derivative.positive_height] with P hz;apply Integrable.of_integral_ne_zero
    change (∫ t,insertion h l a b c e P t ∂rays)≠0
    rw [insert_at_bulk h l a b c e hz];positivity [pos hz]
  · apply ((termL1 h l hs).const_mul 2).congr
    filter_upwards [Derivative.positive_height] with P hz
    change 2*term h l a b c e P=_
    rw [←insert_at_bulk h l a b c e hz];apply integral_congr_ae
    filter_upwards [rays_active] with t ht
    obtain ⟨hi,hj,hk,hn⟩:=ht
    change insertion h l a b c e P t=‖insertion h l a b c e P t‖
    rw [Real.norm_of_nonneg];cases h <;> cases l <;> unfold insertion tagged mask choice aux <;> simp <;> positivity

lemma factor_tag (h l:Bool) (a b c e:E4) (P:Point 4) (t:Params):
    insertion h l a b c e P t=tagM h l a b c e t*P.1^2*mixedJ a b c e P t:=by
  cases h <;> cases l <;> simp [insertion,tagM,mixedJ,tagged,pm,mask,choice] <;> ring

end AdS5CFT4.Protected.Witten.VectorExchange
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.joint_L1
