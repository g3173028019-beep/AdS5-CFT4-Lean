import AdS5CFT4.Gauge.ChaosMatchedSolution
/-! # Physical blowdown, distinct zero/pole tangents and the original KS equation
The regular first-order field has its own derivative-derived second
order mode; the moving apparent master pole is not divided out.
Both square roots of the same physical k² satisfy the original equation.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Real Set Filter Rad Euler
open AdS5CFT4.Gauge.BulkSound (f regular)
open scoped Topology
def omega (p:Param):ℂ:=I*(1-lam p.1 p.2)
def momSq (p:Param):ℂ:=3*tau p.1 p.2
theorem physical_params {p:Param} (D:Divs p) {q:ℂ} (Q:q^2=momSq p):
    q≠0 ∧ 3*(omega p/q)^2-2=p.1 ∧ 1+I*(omega p/q)*q=lam p.1 p.2:=by
  have n:1-lam p.1 p.2≠0:=D.2
  have z:2+p.1≠0:=D.1
  have j:momSq p≠0:=by unfold momSq tau;exact mul_ne_zero (by norm_num) (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ n)) z)
  have qn:q≠0:=by intro e;rw [e,zero_pow (by norm_num:2≠0)] at Q;exact j Q.symm
  refine ⟨qn,?_,?_⟩
  · rw [div_pow,Q];unfold omega momSq tau;rw [mul_pow,I_sq]
    field_simp [n,z];ring
  · unfold omega;field_simp [qn];rw [I_sq];ring
theorem coeff_derivs (p:Param) {u:ℝ} (h:u∈IV):
    HasDerivAt (fun u:ℝ=>A p.1 p.2 u) (Ad p.1 p.2 u) u ∧ HasDerivAt (fun u:ℝ=>B p.1 u) (Bd p.1 u) u:=by
  have U:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have p1:1+(u:ℂ)≠0:=by exact_mod_cast (show 1+u≠0 by have z:=h.1;positivity)
  have sd:HasDerivAt (fun x:ℝ=>S p.1 p.2 x) (Sd p.1 p.2 u) u:=by
    apply ((U.const_mul (sig p.1 p.2)).add ((hasDerivAt_const u (tau p.1 p.2)).fun_div (U.const_add 1) p1)).congr_deriv
    unfold Sd;field_simp [p1] <;>ring
  have ge:HasDerivAt (fun x:ℝ=>G p.1 x) (2*(u:ℂ)) u:=by
    have k:=((U.pow 2).sub_const (1:ℂ)).const_add p.1
    apply (k.congr_deriv (by norm_num)).congr_of_eventuallyEq
    filter_upwards with t;unfold G f;simp only [Pi.pow_apply];ring
  constructor
  · apply ((ge.mul sd).sub (U.const_mul (lam p.1 p.2))).congr_deriv
    unfold Ad;ring
  · apply (ge.pow 2).congr_deriv;unfold Bd;norm_num <;>ring
theorem original_mode {p:Param} (DP:Divs p) {W:ℝ→ℂ × ℂ} (P:physical p W IV)
    {q:ℂ} (Q:q^2=momSq p) {u:ℝ} (h:u∈IV):
    regular (omega p/q) q u (W u).1 (deriv (fun t=>(W t).1) u) (deriv (deriv (fun t=>(W t).1)) u)=0:=by
  have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have n:(u:ℂ)≠0:=ofReal_ne_zero.mpr h.1.ne'
  have p1:1+(u:ℂ)≠0:=by exact_mod_cast (show 1+u≠0 by have z:=h.1;positivity)
  have F:f (u:ℂ)≠0:=by unfold f;exact_mod_cast (show 1-u^2≠0 by nlinarith [mul_pos (sub_pos.mpr h.2) (show 0<1+u by have z:=h.1;positivity)])
  have fD:HasDerivAt (fun t:ℝ=>f t) (-2*(u:ℂ)) u:=by
    apply ((U.pow 2).const_sub 1).congr_deriv;norm_num <;>ring
  let y:=fun t:ℝ=>(slope p t (W t)).1
  let z:=fun t:ℝ=>(slope p t (W t)).2
  have Y:HasDerivAt (fun t=>(W t).1) (y u) u:=by simpa using (P u h).hasFDerivAt.fst.hasDerivAt
  have Z:HasDerivAt (fun t=>(W t).2) (z u) u:=by simpa using (P u h).hasFDerivAt.snd.hasDerivAt
  obtain ⟨a,b⟩:=coeff_derivs p h
  have yd:=(((a.mul Y).add (b.mul Z)).div fD F)
  have e:∀ᶠ t:ℝ in 𝓝 u,deriv (fun t=>(W t).1) t=y t:=by
    filter_upwards [isOpen_Ioo.mem_nhds h] with t ht
    have Yt:HasDerivAt (fun x=>(W x).1) (y t) t:=by simpa using (P t ht).hasFDerivAt.fst.hasDerivAt
    exact Yt.deriv
  have yd':HasDerivAt y _ u:=yd
  have yy:=yd'.congr_of_eventuallyEq e
  have A0:f (u:ℂ)*y u=A p.1 p.2 u*(W u).1+B p.1 u*(W u).2:=by
    unfold y slope;field_simp [F]
  have Z0:f (u:ℂ)*z u=C p.1 p.2 u*(W u).1+D p.1 p.2 u*(W u).2:=by
    unfold z slope;field_simp [F]
  have der:f (u:ℂ)*deriv (deriv (fun t=>(W t).1)) u-2*(u:ℂ)*y u=
       Ad p.1 p.2 u*(W u).1+A p.1 p.2 u*y u+Bd p.1 u*(W u).2+B p.1 u*z u:=by
    rw [yy.deriv];simp only [Pi.add_apply,Pi.mul_apply];field_simp [F];linear_combination -(2*(u:ℂ))*A0
  obtain ⟨_,E,J⟩:=physical_params DP Q
  rw [original E J Q p1 (W u).1 _ _,Y.deriv]
  exact eliminate n p1 F A0 Z0 der
theorem blowdown_tangent {r:ℂ→ℂ} {b:ℂ} (r0:r 0=b) (rd:DifferentiableAt ℂ r 0):
    HasDerivAt (fun e=>omega (e,r e)) (-I*b) 0 ∧
    HasDerivAt (fun e=>momSq (e,r e)) (3*(b+1/4)) 0:=by
  have L:=((hasDerivAt_id (0:ℂ)).mul rd.hasDerivAt).congr_deriv (show _=b by simp [r0])
  have d:HasDerivAt (fun e:ℂ=>1-e*r e) (-b) 0:=L.const_sub 1
  constructor
  · exact (d.const_mul I).congr_deriv (by ring)
  · unfold momSq tau lam
    have q:HasDerivAt (fun e:ℂ=>2+e) 1 0:=(hasDerivAt_id (0:ℂ)).const_add 2
    apply (((d.pow 2).neg.div q (by norm_num)).const_mul 3).congr_deriv
    norm_num <;>ring
theorem distinct_physical_tangents:
    det (-I*Star.poleSlope,3*(Star.poleSlope+1/4))
      (-I*Star.zeroSlope,3*(Star.zeroSlope+1/4))≠0:=by
  have e:det (-I*Star.poleSlope,3*(Star.poleSlope+1/4))
      (-I*Star.zeroSlope,3*(Star.zeroSlope+1/4))=
      -(3*I/4)*(Star.poleSlope-Star.zeroSlope):=by unfold det;ring
  rw [e];exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (by norm_num))) (sub_ne_zero.mpr Star.distinct_directions)
theorem physical_crossing:
    ∃hp np sp hz nz sz:ℝ,∃rp rz:ℂ→ℂ,
      rp 0=Star.poleSlope ∧ rz 0=Star.zeroSlope ∧
      DifferentiableAt ℂ rp 0 ∧ DifferentiableAt ℂ rz 0 ∧
      (∀ᶠ e:ℂ in 𝓝 0,good hp np sp (e,rp e) ∧
         DEN hp np (e,rp e)=0 ∧ NUM hp sp (e,rp e)≠0 ∧
         ∃W:ℝ→ℂ × ℂ,physical (e,rp e) W IV ∧
           (∀u:ℝ,u≤m→W u=up np sp (e,rp e) 0 1 u) ∧
           ∀q:ℂ,q^2=momSq (e,rp e)→∀u∈IV,
             regular (omega (e,rp e)/q) q u (W u).1 (deriv (fun t=>(W t).1) u) (deriv (deriv (fun t=>(W t).1)) u)=0) ∧
      (∀ᶠ e:ℂ in 𝓝 0,good hz nz sz (e,rz e) ∧
         retarded hz nz sz (e,rz e)=0 ∧
         ∃W:ℝ→ℂ × ℂ,physical (e,rz e) W IV ∧
          (∀u:ℝ,u≤m→W u=up nz sz (e,rz e) 1 0 u) ∧
          ∀q:ℂ,q^2=momSq (e,rz e)→∀u∈IV,
            regular (omega (e,rz e)/q) q u (W u).1 (deriv (fun t=>(W t).1) u) (deriv (deriv (fun t=>(W t).1)) u)=0):=by
  obtain ⟨hp,np,sp,rp,rp0,rpd,pole,_⟩:=actual_pole
  obtain ⟨hz,nz,sz,rz,rz0,rzd,zero,_⟩:=actual_zero
  refine ⟨hp,np,sp,hz,nz,sz,rp,rz,rp0,rz0,rpd,rzd,?_,?_⟩
  · filter_upwards [pole] with e h
    obtain ⟨c,cn,W,P,L,R⟩:=physical_pole_mode h.1 h.2.1 h.2.2
    exact ⟨h.1,h.2.1,h.2.2,W,P,L,fun q Q u hu=>original_mode h.1.1 P Q hu⟩
  · filter_upwards [zero] with e h
    obtain ⟨c,cn,W,P,L,R⟩:=physical_response h.1 h.2.2.1
    have L0:∀u:ℝ,u≤m→W u=up nz sz (e,rz e) 1 0 u:=by intro u hu;rw [L u hu,h.2.2.2]
    exact ⟨h.1,h.2.2.2,W,P,L0,fun q Q u hu=>original_mode h.1.1 P Q hu⟩
#print axioms physical_crossing
#print axioms original_mode
#print axioms blowdown_tangent
#print axioms distinct_physical_tangents
end AdS5CFT4.Gauge.Chaos.Detune.Code

