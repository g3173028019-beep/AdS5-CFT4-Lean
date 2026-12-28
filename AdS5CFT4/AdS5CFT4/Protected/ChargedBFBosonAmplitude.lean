import AdS5CFT4.Protected.ChargedBFBosonAction
import AdS5CFT4.Protected.ChargedBFBosonRadial
noncomputable section
namespace AdS5CFT4.Protected.ChargedBFStar.Amp
open Real AdS5CFT4.Protected.ChargedBFStar
def lin(a b t:ℝ):ℝ:=a+t*b
def e(a t:ℝ):ℝ:=exp (t*a)
def q(a b t:ℝ):ℝ:=1+t*(lin a b t)^2
lemma linJ(a b:ℝ):HasDerivAt (lin a b) b 0:=by convert ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a using 1 <;>first | rfl | ring
lemma eJ(a:ℝ):HasDerivAt (e a) a 0:=by convert ((hasDerivAt_id' (0:ℝ)).mul_const a).exp using 1 <;>first | rfl | simp
lemma qJ(a b:ℝ):HasDerivAt (q a b) (a^2) 0:=by
 convert (((hasDerivAt_id' (0:ℝ)).mul ((linJ a b).pow 2)).const_add 1) using 1
 · rfl
 · simp [lin,Pi.pow_apply]
lemma sqrtJ(a b:ℝ):HasDerivAt (fun t=>sqrt (q a b t)) (a^2/2) 0:=by
 convert (Real.hasDerivAt_sqrt (show q a b 0≠0 by simp [q])).comp 0 (qJ a b) using 1
 · rfl
 · norm_num [q,lin] <;>ring
def vAmp(a b u t:ℝ):ℝ:=2*e (2*u) t*t*(lin a b t)^2-8*e (u/2) t*sqrt (q a b t)-4*e (-u) t
def uAmp(a b u t:ℝ):ℝ:=4*e (2*u) t*t*(lin a b t)^2-4*e (u/2) t*sqrt (q a b t)+4*e (-u) t
lemma vJet(a b u:ℝ):HasDerivAt (vAmp a b u) (-2*a^2) 0:=by
 have H:=(((eJ (2*u)).mul (hasDerivAt_id' (0:ℝ))).mul ((linJ a b).pow 2)).const_mul 2
 have K:=((eJ (u/2)).mul (sqrtJ a b)).const_mul 8
 convert (H.sub K).sub ((eJ (-u)).const_mul 4) using 1
 · funext t;unfold vAmp;simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply] <;>ring
 · norm_num [lin,e,q,Pi.mul_apply,Pi.pow_apply] <;>ring
lemma uJet(a b u:ℝ):HasDerivAt (uAmp a b u) (2*a^2-6*u) 0:=by
 have H:=(((eJ (2*u)).mul (hasDerivAt_id' (0:ℝ))).mul ((linJ a b).pow 2)).const_mul 4
 have K:=((eJ (u/2)).mul (sqrtJ a b)).const_mul 4
 convert (H.sub K).add ((eJ (-u)).const_mul 4) using 1
 · funext t;unfold uAmp;simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply] <;>ring
 · norm_num [lin,e,q,Pi.mul_apply,Pi.pow_apply] <;>ring
lemma actual_potential_u(u p:ℝ):HasDerivAt (fun x=>pot x p) (4*exp (2*u)*p^2-4*exp (u/2)*S p+4*exp (-u)) u:=by
 have X:=hasDerivAt_id' u
 convert ((((X.const_mul 2).exp.const_mul (2*p^2)).sub ((X.div_const 2).exp.const_mul (8*S p))).sub ((X.neg.exp).const_mul 4)) using 1
 · funext x;unfold pot;simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply] <;>ring
 · simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply] <;>ring
theorem actual_vAmp(a b u t:ℝ)(ht:0≤t):pot (t*u) (sqrt t*lin a b t)=vAmp a b u t:=by
 unfold pot S vAmp q e;rw [mul_pow,Real.sq_sqrt ht,show 2*(t*u)=t*(2*u) by ring,show t*u/2=t*(u/2) by ring,show -(t*u)=t*(-u) by ring];ring
/-- V_ρ/ρ analytic extension at ρ=0, from actual pot_p. -/
def force(a b u t:ℝ):ℝ:=4*e (2*u) t-8*e (u/2) t/sqrt (q a b t)
lemma forceJ(a b u:ℝ):HasDerivAt (force a b u) (4*u+4*a^2) 0:=by
 have K:=((eJ (u/2)).div (sqrtJ a b) (by norm_num [q])).const_mul 8
 convert ((eJ (2*u)).const_mul 4).sub K using 1
 · funext t;unfold force;simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply] <;>ring
 · norm_num [q,e,lin] <;>ring
def potentialTerm(a b u t:ℝ):ℝ:= -(q a b t*lin a b t*force a b u t)
theorem potentialJ(a b u:ℝ):HasDerivAt (potentialTerm a b u) (4*b-4*u*a) 0:=by
 convert ((((qJ a b).mul (linJ a b)).mul (forceJ a b u)).neg) using 1
 · rfl
 · norm_num [q,lin,force,e,Pi.mul_apply] <;>ring
def timeTerm(F a b d A w t:ℝ):ℝ:=q a b t*e (2*d) t*(lin 2 (w-2*A) t)^2*lin a b t/F
theorem timeJ(F a b d A w:ℝ):HasDerivAt (timeTerm F a b d A w) ((4*b+4*a*(a^2+2*d+w-2*A))/F) 0:=by
 have H:=(((qJ a b).mul (eJ (2*d))).mul ((linJ 2 (w-2*A)).pow 2)).mul (linJ a b)
 convert H.div_const F using 1
 · rfl
 · norm_num [q,lin,e,Pi.mul_apply,Pi.pow_apply] <;>ring
def radialTerm(r t:ℝ):ℝ:=f r*lin (hpp r) (cubicpp r) t+(2*r+3*f r/r)*lin (hp r) (cubicp r) t-f r*redp r*t*lin (hp r) (cubicp r) t-t*f r*lin (h r) (cubic r) t*(lin (hp r) (cubicp r) t)^2/q (h r) (cubic r) t
lemma radialJ(r:ℝ):HasDerivAt (radialTerm r) (f r*cubicpp r+(2*r+3*f r/r)*cubicp r-f r*redp r*hp r-f r*h r*(hp r)^2) 0:=by
 have H:=(linJ (hpp r) (cubicpp r)).const_mul (f r)
 have K:=(linJ (hp r) (cubicp r)).const_mul (2*r+3*f r/r)
 have I:=((hasDerivAt_id' (0:ℝ)).mul (linJ (hp r) (cubicp r))).const_mul (f r*redp r)
 have L:=((((hasDerivAt_id' (0:ℝ)).mul (linJ (h r) (cubic r))).mul ((linJ (hp r) (cubicp r)).pow 2)).div (qJ (h r) (cubic r)) (by simp [q])).const_mul (f r)
 convert (((H.add K).sub I).sub L) using 1
 · funext t;unfold radialTerm;simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply] <;>ring
 · norm_num [lin,q,Pi.mul_apply,Pi.pow_apply] <;>ring
/-- Original radial scalar density and Euler shape. -/
def scalarL(F time u p dp:ℝ):ℝ:= -F*dp^2/(2*(1+p^2))+time*p^2/2-pot u p
theorem scalar_variations(F time u p dp:ℝ):HasDerivAt (fun x=>scalarL F time u x dp) (F*p*dp^2/(1+p^2)^2+time*p-p*(4*exp (2*u)-8*exp (u/2)/S p)) p ∧ HasDerivAt (scalarL F time u p) (-F*dp/(1+p^2)) dp:=by
 constructor
 · have D:=((hasDerivAt_id' p).pow 2).const_add 1
   have K:=(hasDerivAt_const p (-F*dp^2/2)).div D (by change 1+p^2≠0;positivity)
   have R:=((hasDerivAt_id' p).pow 2).const_mul (time/2)
   convert (K.add R).sub (pot_p u p) using 1
   · funext x;unfold scalarL;simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply] <;> field_simp [show 1+x^2≠0 by positivity,show 1+p^2≠0 by positivity] <;>ring
   · try simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply]
     field_simp [show 1+p^2≠0 by positivity] <;>ring
 · have K:=((hasDerivAt_id' dp).pow 2).const_mul (-F/(2*(1+p^2)))
   convert (K.add_const (time*p^2/2)).sub_const (pot u p) using 1
   · funext x;unfold scalarL;simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply] <;> field_simp [show 1+x^2≠0 by positivity,show 1+p^2≠0 by positivity] <;>ring
   · try simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply]
     field_simp [show 1+p^2≠0 by positivity] <;>ring
theorem euler_shape(F C p dp ddp time Vp:ℝ):
 (1+p^2)*(F*ddp/(1+p^2)+C*dp/(1+p^2)-2*F*p*dp^2/(1+p^2)^2+F*p*dp^2/(1+p^2)^2+time*p-Vp)=F*ddp+C*dp-F*p*dp^2/(1+p^2)+(1+p^2)*time*p-(1+p^2)*Vp:=by
 field_simp [show 1+p^2≠0 by positivity] <;>ring
/-- Exact analytic extension after canceling the common ε. t=ε²,
order t corrections only; no full all-order solution. -/
def wave(r w t:ℝ):ℝ:=radialTerm r t+timeTerm (f r) (h r) (cubic r) (red r) (elec r) w t+potentialTerm (h r) (cubic r) (neutral r) t
theorem actual_ground(r:ℝ)(hr:r≠0):wave r 0 0=0:=by
 norm_num [wave,radialTerm,timeTerm,potentialTerm,force,q,e,lin]
 unfold hpp hp h;field_simp [hr,(fp r).ne'] <;>unfold f <;>ring
theorem actual_cubic(r w:ℝ)(hr:r≠0):HasDerivAt (wave r w) (4*w*(h r)^2) 0:=by
 have H:=((radialJ r).add (timeJ (f r) (h r) (cubic r) (red r) (elec r) w)).add (potentialJ (h r) (cubic r) (neutral r))
 convert H using 1
 · rfl
 · unfold cubicpp cubicp cubic red redp neutral elec hp hpp h
   field_simp [hr,(fp r).ne'] <;>unfold f <;>ring
theorem zero_shift(r:ℝ)(hr:r≠0):HasDerivAt (wave r 0) 0 0:=by simpa using actual_cubic r 0 hr
#print axioms actual_potential_u
#print axioms actual_vAmp
#print axioms vJet
#print axioms uJet
#print axioms potentialJ
#print axioms scalar_variations
#print axioms radialJ
#print axioms actual_cubic
#print axioms zero_shift
end AdS5CFT4.Protected.ChargedBFStar.Amp
