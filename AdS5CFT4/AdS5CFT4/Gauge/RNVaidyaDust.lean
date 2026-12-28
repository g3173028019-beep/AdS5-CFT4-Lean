import AdS5CFT4.Gauge.RNVaidyaEinstein
import AdS5CFT4.Gauge.RNVaidyaMaxwell
import AdS5CFT4.Gauge.VaidyaNullDust
/-! External null matter required by the actual time-dependent RN
solution. The density is not automatically nonnegative: electric
charging subtracts radial energy in the precise 5d ratio. NEC here
means the *external dust*, not the sum of dust and Maxwell stress. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVaidya
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Charge
open AdS5CFT4.Gauge.Vaidya Ix
def amplitude(G a dm da r:ℝ):ℝ:=(3*dm/(2*r^3)-a*da/r^5)/(8*Real.pi*G)
def stress(G a dm da r:ℝ)(i j:Ix):ℝ:=if i=v ∧ j=v then amplitude G a dm da r else 0
theorem original_extra {G r:ℝ}(gp:0<G)(rp:0<r)(a dm da:ℝ)(i j:Ix):
    extra a dm da r i j=8*Real.pi*G*stress G a dm da r i j:=by
  unfold extra stress amplitude fv
  split_ifs
  · field_simp [gp.ne',rp.ne',Real.pi_ne_zero];ring
  · ring
theorem sourced_Einstein {L G t r:ℝ}{m a dm da:Time}
    (M:∀s,HasDerivAt m (dm s) s)(A:∀s,HasDerivAt a (da s) s)
    (lp:0<L)(gp:0<G)(rp:0<r)(b:Time)(i j:Ix):
    Ricci L m a t r i j+4/L^2*g L m a t r i j-
      source L r (f L m a t r) (realF b a t r) i j=
      8*Real.pi*G*stress G (a t) (dm t) (da t) r i j:=by
  have E:realF b a t r=electric (fluxE (a t) r):=by funext i j;exact true_field b a t rp i j
  rw [E,true_Einstein M A lp rp,original_extra gp rp]
  ring
theorem stress_pair(G a dm da r:ℝ)(p q:Ix→ℝ):
    AdS5CFT4.Gauge.Vaidya.pair (stress G a dm da r) p q=amplitude G a dm da r*p v*q v:=by
  simp [AdS5CFT4.Gauge.Vaidya.pair,sum5,stress] <;> ring_nf <;> simp
theorem amplitude_nonneg_iff {G r:ℝ}(gp:0<G)(rp:0<r)(a dm da:ℝ):
    0≤amplitude G a dm da r ↔ 0≤3*dm*r^2-2*a*da:=by
  have E:amplitude G a dm da r=(3*dm*r^2-2*a*da)/(16*Real.pi*G*r^5):=by
    unfold amplitude;field_simp [gp.ne',rp.ne',Real.pi_ne_zero];ring
  rw [E,le_div_iff₀ (by positivity:0<16*Real.pi*G*r^5),zero_mul]
theorem external_NEC {L G r:ℝ}(gp:0<G)(rp:0<r)(a dm da F:ℝ):
    (∀p:Ix→ℝ,AdS5CFT4.Gauge.Vaidya.pair (metric L r F) p p=0→0≤AdS5CFT4.Gauge.Vaidya.pair (stress G a dm da r) p p)↔
      2*a*da≤3*dm*r^2:=by
  rw [←sub_nonneg,←amplitude_nonneg_iff gp rp]
  constructor
  · intro H
    have P:=H (outgoing F) (actual_outgoing_null L r F)
    simpa [stress_pair,outgoing] using P
  · intro H p _
    rw [stress_pair,show amplitude G a dm da r*p v*p v=amplitude G a dm da r*(p v)^2 by ring]
    positivity
def criticalRadius(a dm da:ℝ):ℝ:=sqrt (2*a*da/(3*dm))
theorem critical_radius {L G r a dm da:ℝ}(gp:0<G)(rp:0<r)(mp:0<dm)(cp:0<a*da)(F:ℝ):
    (∀p:Ix→ℝ,AdS5CFT4.Gauge.Vaidya.pair (metric L r F) p p=0→0≤AdS5CFT4.Gauge.Vaidya.pair (stress G a dm da r) p p)↔
      criticalRadius a dm da≤r:=by
  rw [external_NEC gp rp,criticalRadius]
  have C:0≤2*a*da/(3*dm):=by rw [mul_assoc];exact div_nonneg (mul_nonneg (by norm_num) cp.le) (by positivity)
  rw [Real.sqrt_le_iff]
  constructor
  · intro H
    refine ⟨rp.le,?_⟩
    apply (div_le_iff₀ (by positivity:0<3*dm)).2
    linear_combination H
  · intro H
    have D:2*a*da≤r^2*(3*dm):=(div_le_iff₀ (by positivity:0<3*dm)).1 H.2
    linear_combination D
#print axioms sourced_Einstein
#print axioms external_NEC
#print axioms critical_radius
end AdS5CFT4.Gauge.RNVaidya
