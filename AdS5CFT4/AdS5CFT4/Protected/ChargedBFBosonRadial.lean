import AdS5CFT4.Gauge.BosonStarGeometry
noncomputable section
namespace AdS5CFT4.Protected.ChargedBFStar
open Real Filter Set
open scoped Topology
open AdS5CFT4.Gauge.BosonStar (temp rad sphere)
def f(r:ℝ):ℝ:=1+r^2
lemma fp(r:ℝ):0<f r:=by unfold f;positivity
def h(r:ℝ):ℝ:=1/f r
def hp(r:ℝ):ℝ:= -2*r*(h r)^2
def hpp(r:ℝ):ℝ:= -2*(h r)^2+8*r^2*(h r)^3
lemma f_jet(r:ℝ):HasDerivAt f (2*r) r:=by unfold f;convert ((hasDerivAt_id' r).pow 2).const_add 1 using 1 <;>ring
lemma h_jet(r:ℝ):HasDerivAt h (hp r) r:=by
 convert (hasDerivAt_const r (1:ℝ)).div (f_jet r) (fp r).ne' using 1
 · rfl
 · unfold hp h;field_simp [(fp r).ne'] <;>ring
lemma hp_jet(r:ℝ):HasDerivAt hp (hpp r) r:=by
 convert ((hasDerivAt_id' r).const_mul (-2)).mul ((h_jet r).pow 2) using 1
 · rfl
 · unfold hpp hp;simp only [Pi.pow_apply];ring
def red(r:ℝ):ℝ:=(h r)^2/6
def redp(r:ℝ):ℝ:=h r*hp r/3
def redpp(r:ℝ):ℝ:=((hp r)^2+h r*hpp r)/3
def elec(r:ℝ):ℝ:=h r/2
def neutral(r:ℝ):ℝ:= -h r/3
def cubic(r:ℝ):ℝ:=-(h r)^2/3+(h r)^3/3
def cubicp(r:ℝ):ℝ:=((h r)^2-2*h r/3)*hp r
def cubicpp(r:ℝ):ℝ:=(2*h r-2/3)*(hp r)^2+((h r)^2-2*h r/3)*hpp r
lemma red_jet(r:ℝ):HasDerivAt red (redp r) r:=by convert ((h_jet r).pow 2).div_const 6 using 1 <;>first | rfl | unfold redp;ring
lemma redp_jet(r:ℝ):HasDerivAt redp (redpp r) r:=by convert ((h_jet r).mul (hp_jet r)).div_const 3 using 1 <;>first | rfl | unfold redpp;ring
lemma elec_jet(r:ℝ):HasDerivAt elec (hp r/2) r:=(h_jet r).div_const 2
lemma neutral_jet(r:ℝ):HasDerivAt neutral (-hp r/3) r:=(h_jet r).neg.div_const 3
lemma cubic_jet(r:ℝ):HasDerivAt cubic (cubicp r) r:=by
 convert (((h_jet r).pow 2).neg.div_const 3).add (((h_jet r).pow 3).div_const 3) using 1 <;>first | rfl | unfold cubicp;ring
lemma cubicp_jet(r:ℝ):HasDerivAt cubicp (cubicpp r) r:=by
 have H:=(((h_jet r).pow 2).sub ((h_jet r).const_mul (2/3))).mul (hp_jet r)
 convert H using 1
 · funext x;unfold cubicp;simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply];ring
 · unfold cubicpp;simp only [Pi.sub_apply,Pi.pow_apply];ring
/-- Actual radial source arising at quadratic order;
Maxwell field and neutral scalar stress start one order later. -/
theorem leading_stress(r:ℝ):
 ((4*(h r)^2/f r+f r*(hp r)^2-4*(h r)^2)/2)=0 ∧
 ((4*(h r)^2/f r+f r*(hp r)^2))=4*(h r)^2:=by
 unfold hp h;constructor <;>field_simp [(fp r).ne'] <;>unfold f <;>ring
theorem actual_einstein(r t:ℝ)(hr:r≠0):
 temp (f r) (2*r) 2 (t*redp r) (t*redpp r) r= -4+t*(-2*(h r)^2/f r-2*(h r)^2/3)-t^2*f r*(redp r)^2 ∧
 rad (f r) (2*r) 2 (t*redp r) (t*redpp r) r= -4+t*(f r*(hp r)^2/2-2*(h r)^2/3)-t^2*f r*(redp r)^2 ∧
 sphere (f r) (2*r) (t*redp r) r= -4-2*t*(h r)^2/3:=by
 unfold rad sphere temp redp redpp hp hpp h
 constructor
 · field_simp [hr,(fp r).ne'] <;>unfold f <;>ring
 constructor <;>field_simp [hr,(fp r).ne'] <;>unfold f <;>ring
/-- Original gauge radial action for one Cartan and phase θ=−ωt. -/
def gaugedPhase(r F d u p a ap ω:ℝ):ℝ:=r^3*exp d*(exp (-2*u)*ap^2/2+p^2*(ω-2*a)^2/(2*F))
theorem gauge_variations(r F d u p a ap ω:ℝ):HasDerivAt (fun x=>gaugedPhase r F d u p x ap ω) (-2*r^3*exp d*p^2*(ω-2*a)/F) a ∧ HasDerivAt (fun x=>gaugedPhase r F d u p a x ω) (r^3*exp d*exp (-2*u)*ap) ap:=by
 constructor
 · have E:=((hasDerivAt_id' a).const_mul 2).const_sub ω
   have H:=(((E.pow 2).const_mul (p^2)).div_const (2*F)).const_add (exp (-2*u)*ap^2/2)
   convert H.const_mul (r^3*exp d) using 1
   · funext x;unfold gaugedPhase;simp only [Pi.pow_apply] <;>ring
   · simp [div_eq_mul_inv,mul_inv_rev] <;>ring
 · have H:=(((hasDerivAt_id' ap).pow 2).const_mul (exp (-2*u)/2)).add_const (p^2*(ω-2*a)^2/(2*F))
   convert H.const_mul (r^3*exp d) using 1
   · funext x;unfold gaugedPhase;simp only [Pi.pow_apply] <;>ring
   · ring
theorem actual_gauss(r:ℝ):deriv (fun x=>x^3*hp x/2) r= -4*r^3*(h r)^2/f r:=by
 have E:=(((hasDerivAt_id' r).pow 3).mul (hp_jet r)).div_const 2
 convert E.deriv using 1
 unfold hp hpp h; simp only [Pi.pow_apply];field_simp [(fp r).ne'] <;>unfold f <;>ring
theorem neutral_static(r:ℝ)(hr:r≠0):deriv (fun x=>x^3*f x*(-hp x/3)) r/r^3+4*neutral r=4*(h r)^2/3:=by
 have E:=(((hasDerivAt_id' r).pow 3).mul (f_jet r)).mul ((hp_jet r).neg.div_const 3)
 have H:deriv (fun x=>x^3*f x*(-hp x/3)) r=_:=E.deriv
 rw [H];unfold hp hpp neutral h;simp only [Pi.pow_apply,Pi.mul_apply,Pi.neg_apply];field_simp [hr,(fp r).ne'] <;>unfold f <;>ring
/-- True regular branch with only polynomial powers of h. -/
theorem center:cubic 0=0∧cubicp 0=0∧redp 0=0∧hp 0=0:=by norm_num [cubic,cubicp,redp,hp,h,f]
theorem h_top:Tendsto h atTop (𝓝 0):=by
 have Q:Tendsto f atTop atTop:=by
   apply tendsto_atTop.mpr
   intro b
   filter_upwards [eventually_ge_atTop (|b|+1)] with r hr
   unfold f
   have E:b≤|b|:=le_abs_self b
   have R:0≤r:=by linarith [abs_nonneg b]
   nlinarith [sq_nonneg (r-1)]
 unfold h;simp only [one_div];exact tendsto_inv_atTop_zero.comp Q
theorem uv_no_source:Tendsto (fun r=>f r*cubic r) atTop (𝓝 0) ∧ Tendsto (fun r=>f r*neutral r) atTop (𝓝 (-1/3)) ∧ Tendsto elec atTop (𝓝 0) ∧ Tendsto red atTop (𝓝 0):=by
 have E(r:ℝ):f r*cubic r= -h r/3+(h r)^2/3:=by unfold cubic h;field_simp [(fp r).ne'] <;>ring
 have N(r:ℝ):f r*neutral r= -1/3:=by unfold neutral h;field_simp [(fp r).ne'] <;>ring
 simp_rw [E,N];refine ⟨?_,tendsto_const_nhds,?_,?_⟩
 · simpa using ((h_top.neg.div_const 3).add ((h_top.pow 2).div_const 3))
 · change Tendsto (fun r=>h r/2) atTop (𝓝 0)
   simpa using h_top.div_const 2
 · change Tendsto (fun r=>(h r)^2/6) atTop (𝓝 0)
   simpa using (h_top.pow 2).div_const 6
#print axioms actual_einstein
#print axioms gauge_variations
#print axioms actual_gauss
#print axioms neutral_static
#print axioms uv_no_source
end AdS5CFT4.Protected.ChargedBFStar
