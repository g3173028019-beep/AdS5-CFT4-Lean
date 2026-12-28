import AdS5CFT4.Protected.VectorExchangeBoundary

/-! The first new equal-pair SO(6) vector source, with charge-three
scalar legs. The response is independently solved from the genuine exterior
and Maxwell operators, not an extrapolation of the charge-two diagram.
The full tower of non-Killing vector fields is not included. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Three
open Real Filter
open scoped Topology

def u(a b p:P):ℝ:=K p a*K p b
def sumV(a b p:P)(j:I):ℝ:=v p a j+v p b j
def w(a b p:P)(j:I):ℝ:=v p a j-v p b j
def factor(a b p:P):ℝ:=1/(2*Q a b)+u a b p/2
def fieldFactor(a b p:P):ℝ:=1/(2*Q a b)+u a b p
def A(a b p:P)(j:I):ℝ:=factor a b p*potential a b p j
def F(a b p:P)(i j:I):ℝ:=fieldFactor a b p*wedge a b p i j
def J(a b p:P)(j:I):ℝ:=K p b^3*fgrad (fun x=>K x a^3) p j-
 K p a^3*fgrad (fun x=>K x b^3) p j

lemma uD {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i:I):
 HasDerivAt (fun t=>u a b (seg p i t)) (u a b p*sumV a b p i/p 0) 0:=by
 convert (kD hz ha i).fun_mul (kD hz hb i) using 1 <;> simp [u,sumV] <;> ring

lemma factorD {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i:I):
 HasDerivAt (fun t=>factor a b (seg p i t)) (u a b p*sumV a b p i/(2*p 0)) 0:=by
 convert ((uD hz ha hb i).div_const 2).const_add (1/(2*Q a b)) using 1
 · unfold factor;funext t;ring
 · ring

lemma fieldFactorD {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i:I):
 HasDerivAt (fun t=>fieldFactor a b (seg p i t)) (u a b p*sumV a b p i/p 0) 0:=by
 convert (uD hz ha hb i).const_add (1/(2*Q a b)) using 1
 unfold fieldFactor;funext t;ring

lemma original_current {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(j:I):
 J a b p j=3*u a b p^3*w a b p j:=by
 unfold J fgrad dir;rw [((kD hz ha j).fun_pow 3).deriv,((kD hz hb j).fun_pow 3).deriv]
 unfold u w;simp only [seg0];norm_num;field_simp [hz.ne'] <;> ring

lemma basePotential(a b p:P)(j:I):potential a b p j=u a b p*w a b p j/(4*Q a b):=by
 unfold potential grad u w;ring
lemma baseWedge(a b p:P)(i j:I):wedge a b p i j=u a b p*(sumV a b p i*w a b p j-sumV a b p j*w a b p i)/(4*Q a b):=by
 unfold wedge grad u w sumV;ring

lemma potential_reg {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j:I):
 regular (fun x=>potential a b x j) p i:=by
 unfold regular potential
 exact (((kD hz hb i).differentiableAt.mul (grad_reg hz ha i j)).sub
 ((kD hz ha i).differentiableAt.mul (grad_reg hz hb i j))).div_const _
lemma wedge_reg {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(k i j:I):
 regular (fun x=>wedge a b x i j) p k:=by
 unfold regular wedge
 exact (((grad_reg hz hb k i).mul (grad_reg hz ha k j)).sub
 ((grad_reg hz ha k i).mul (grad_reg hz hb k j))).div_const _

lemma potential_cov {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j:I):
 dcov (A a b) p i j=factor a b p*dcov (potential a b) p i j+u a b p*sumV a b p i/2*potential a b p j:=by
 unfold dcov A dir
 rw [((factorD hz ha hb i).fun_mul (potential_reg hz ha hb i j).hasDerivAt).deriv]
 simp only [seg0];field_simp [hz.ne'] <;> ring

theorem actual_exterior {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(i j:I):
 exterior (A a b) p i j=F a b p i j:=by
 unfold exterior;rw [potential_cov hz ha hb,potential_cov hz ha hb]
 calc _=factor a b p*exterior (potential a b) p i j+u a b p/2*(sumV a b p i*potential a b p j-sumV a b p j*potential a b p i):=by unfold exterior;ring
      _=_:=by rw [field_strength hz ha hb];simp only [basePotential,baseWedge];unfold factor F fieldFactor;rw [baseWedge];ring

lemma two_cov {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(k i j:I):
 d2 (F a b) p k i j=fieldFactor a b p*d2 (wedge a b) p k i j+u a b p*sumV a b p k*wedge a b p i j:=by
 unfold d2 F dir
 rw [((fieldFactorD hz ha hb k).fun_mul (wedge_reg hz ha hb k i j).hasDerivAt).deriv]
 simp only [seg0];field_simp [hz.ne'] <;> ring

lemma sum_ss {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0):
 (∑i:I,sumV a b p i*sumV a b p i)=4-4*Q a b*u a b p:=by
 have H:=gradient_dot hz ha hb
 have E (i:I):sumV a b p i*sumV a b p i=v p a i*v p a i+v p b i*v p b i+2*(v p a i*v p b i):=by unfold sumV;ring
 simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum]
 change inner5 (v p a) (v p a)+inner5 (v p b) (v p b)+2*inner5 (v p a) (v p b)=_
 rw [gradient_unit hz ha,gradient_unit hz hb,H];unfold u;ring
lemma sum_sw {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0):
 (∑i:I,sumV a b p i*w a b p i)=0:=by
 have E (i:I):sumV a b p i*w a b p i=v p a i*v p a i-v p b i*v p b i:=by unfold sumV w;ring
 simp_rw [E,Finset.sum_sub_distrib]
 change inner5 (v p a) (v p a)-inner5 (v p b) (v p b)=0
 rw [gradient_unit hz ha,gradient_unit hz hb];ring
lemma contraction {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(j:I):
 (∑i:I,sumV a b p i*wedge a b p i j)=u a b p/(4*Q a b)*(4-4*Q a b*u a b p)*w a b p j:=by
 have E (i:I):sumV a b p i*wedge a b p i j=
   (u a b p/(4*Q a b))*((sumV a b p i*sumV a b p i)*w a b p j-sumV a b p j*(sumV a b p i*w a b p i)):=by rw [baseWedge];ring
 simp_rw [E,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_mul]
 rw [sum_ss hz ha hb,←Finset.mul_sum,sum_sw hz ha hb];ring

theorem actual_divergence {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(d:Q a b≠0)(j:I):
 -divergence (F a b) p j=J a b p j:=by
 unfold divergence;simp_rw [two_cov hz ha hb,Finset.sum_add_distrib,←Finset.mul_sum]
 have E(i:I):u a b p*sumV a b p i*wedge a b p i j=u a b p*(sumV a b p i*wedge a b p i j):=by ring
 simp_rw [E,←Finset.mul_sum]
 change -(fieldFactor a b p*divergence (wedge a b) p j+u a b p*∑i:I,sumV a b p i*wedge a b p i j)=_
 rw [div_wedge hz ha hb d,current_evaluated hz ha hb,contraction hz ha hb,original_current hz ha hb]
 unfold fieldFactor u w;field_simp [d];ring

private lemma true_two_cov {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(k i j:I):
 d2 (exterior (A a b)) p k i j=d2 (F a b) p k i j:=by
 have C:∀ᶠ t in 𝓝 (0:ℝ),0<seg p k t 0:=(pD p k 0).continuousAt.eventually (by simpa using (lt_mem_nhds hz))
 have E:(fun t=>exterior (A a b) (seg p k t) i j)=ᶠ[𝓝 0] fun t=>F a b (seg p k t) i j:=C.mono (fun t h=>actual_exterior h ha hb i j)
 unfold d2 dir;rw [E.deriv_eq];simp_rw [actual_exterior hz ha hb]

theorem sourced_Maxwell_three {a b p:P}(hz:0<p 0)(ha:a 0=0)(hb:b 0=0)(d:Q a b≠0)(j:I):
 -divergence (exterior (A a b)) p j=J a b p j:=by
 unfold divergence;simp_rw [true_two_cov hz ha hb];exact actual_divergence hz ha hb d j

#print axioms actual_exterior
#print axioms sourced_Maxwell_three
end AdS5CFT4.Protected.Witten.VectorExchange.Three
