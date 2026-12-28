import AdS5CFT4.Protected.GravitonFourWitten
import AdS5CFT4.Protected.VectorWittenParameters
/-! # Two genuine derivative insertions open four Schwinger factors
An endpoint hit twice contributes (1)₂=2, not 1². This combinatorics
distinguishes the two shared-leg terms from the crossed and scalar-trace
terms before any Mellin transform or Ward manipulation. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real MeasureTheory Set Filter Contact Four BFExchange
inductive Pattern | ee | eb | be | bb | tr deriving DecidableEq
namespace Pattern
def m:Pattern→ℝ | .ee=>1 | .bb=>3 | _=>2
def n:Pattern→ℝ | .ee=>3 | .bb=>1 | _=>2
def dbl:Pattern→ℝ | .ee | .bb=>8 | _=>4
def select {α:Type*} (f:α→α→α→α→ℝ) (a b c e:α):Pattern→ℝ
  | .ee=>f e a e c | .eb=>f e a b c | .be=>f b a e c | .bb=>f b a b c | .tr=>f b e a c
def coef (g:Pattern) (a b c e:E4):=select (fun i j k l=>dist i j^2*dist k l^2) a b c e g
def actual (g:Pattern) (a b c e:E4) (X:Point 4):=select (fun i j k l=>twoMark a b c e i j k l X) a b c e g
lemma actual_L1 (g:Pattern) {a b c e:E4} (h:separated a b c e):Integrable (g.actual a b c e) (halfSpace 4):=by cases g <;> exact term_L1 h _ _ _ _
lemma coef_pos (g:Pattern) {a b c e:E4} (h:separated a b c e):0<g.coef a b c e:=by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩;cases g <;> simp only [coef,select] <;>
    apply mul_pos <;> apply sq_pos_of_pos <;> apply dist_pos.mpr <;> grind
def pairAux (k A B:ℝ) (s:Pair):=aux 3 A s.1*aux k B s.2
def opened (g:Pattern) (a b c e:E4) (X:Point 4) (t:Params):=g.coef a b c e*X.1^5*
  (pairAux g.m (den X a) (den X b) t.1*pairAux g.n (den X c) (den X e) t.2)
lemma pair_value {k A B:ℝ} (hk:0<k) (hA:0<A) (hB:0<B):
    (∫ s,pairAux k A B s ∂pairs)=A^(-(3:ℝ))*Gamma 3*(B^(-k)*Gamma k):=by
  unfold pairAux;rw [integral_prod_mul (aux _ _) (aux _ _),aux_int (by norm_num) hA,aux_int hk hB]
lemma opened_value (g:Pattern) (a b c e:E4) {X:Point 4} (hz:0<X.1):
    (∫ t,g.opened a b c e X t ∂rays)=g.dbl*g.actual a b c e X:=by
  have dd (y:E4):0<den X y:=by unfold den;positivity
  have M:0<g.m:=by cases g <;> norm_num [m]
  have N:0<g.n:=by cases g <;> norm_num [n]
  unfold opened;rw [integral_const_mul,integral_prod_mul (pairAux _ _ _) (pairAux _ _ _),pair_value M (dd _) (dd _),pair_value N (dd _) (dd _)]
  have leg (d:ℝ) (u:E4):Kraw d X.1 X.2 u=(X.1/den X u)^d:=by rw [Kraw,den,add_comm]
  cases g <;> simp only [m,n,dbl,actual,coef,select,twoMark,Derivative.eta,exchangeDensity,leg,rpow_one,rpow_two,rpow_neg hz.le,rpow_ofNat] <;>
    norm_num [rpow_neg_eq_inv_rpow,Real.Gamma_nat_eq_factorial] <;> field_simp [hz.ne',(dd a).ne',(dd b).ne',(dd c).ne',(dd e).ne'] <;> ring
lemma opened_L1 (g:Pattern) {a b c e:E4} (h:separated a b c e):
    Integrable (Function.uncurry (g.opened a b c e)) ((halfSpace 4).prod rays):=by
  have hm:Measurable (Function.uncurry (g.opened a b c e)):=by unfold Function.uncurry opened pairAux aux den;fun_prop
  have pos {X:Point 4} (hz:0<X.1):0<g.actual a b c e X:=by
    have denP (y:E4):0<den X y:=by unfold den;positivity
    have posK (d:ℝ) (y:E4):0<Kraw d X.1 X.2 y:=by unfold Kraw;positivity
    have H:=g.coef_pos h;cases g <;> unfold actual select twoMark Derivative.eta exchangeDensity <;> simp only [coef,select] at H <;>
      rcases (mul_pos_iff.mp H) with ha|hb <;> rcases ‹_∧_› with ⟨a1,a2⟩ <;> first | positivity [posK 1 a,posK 2 a,posK 1 b,posK 2 c,posK 1 e,denP a,denP b,denP c,denP e] | linarith [sq_nonneg (dist b e),sq_nonneg (dist e a),sq_nonneg (dist b a)]
  have dpos:0<g.dbl:=by cases g <;> norm_num [dbl]
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr;constructor
  · filter_upwards [Derivative.positive_height] with X hz;apply Integrable.of_integral_ne_zero
    change (∫ t,g.opened a b c e X t ∂rays)≠0;rw [opened_value g a b c e hz];exact (mul_pos dpos (pos hz)).ne'
  · apply ((actual_L1 g h).const_mul g.dbl).congr
    filter_upwards [Derivative.positive_height] with X hz;change g.dbl*g.actual a b c e X=_
    rw [←opened_value g a b c e hz];apply integral_congr_ae
    filter_upwards [rays_active] with t ht;rcases ht with ⟨ta,tb,tc,te⟩
    change g.opened a b c e X t=‖g.opened a b c e X t‖
    have H:=coef_pos g h;unfold opened pairAux aux;rw [Real.norm_of_nonneg (by positivity)]
end Pattern
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.Pattern.opened_L1
