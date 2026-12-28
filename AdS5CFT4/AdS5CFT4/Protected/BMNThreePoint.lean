import AdS5CFT4.Protected.BMNExactRatios
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Genuine all-genus double-scaling extremal three-point function
At fixed J²/N→g>0 and fixed positive charge fractions x and 1−x,
the raw Wick answer resums to S(gx)S(g(1−x)), S(t)=2 sinh(t/2)/t.
Normalizing all three external operators by their *own original measured*
norms gives an extra denominator √[S(gx²)S(g(1−x)²)S(g)]. The two
curves are not interchangeable. These are protected free-matrix
observables, not impurity anomalous dimensions or a full string loop sum. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace.BMN
open Real Filter
open scoped Topology
def S(t:ℝ):ℝ:=(exp (t/2)-exp (-t/2))/t
def unitCurve(g x:ℝ):ℝ:=S (g*x)*S (g*(1-x))/sqrt (S (g*x^2)*S (g*(1-x)^2)*S g)
lemma sinh_read(t:ℝ):S t=2*sinh (t/2)/t:=by
 unfold S;rw [Real.sinh_eq];rw [show -(t/2)=-t/2 by ring];ring
lemma pos_S {t:ℝ}(ht:0<t):0<S t:=by rw [sinh_read];positivity
lemma zero_slot {J:ℕ→ℕ}:Tendsto (fun N=>(0:ℝ)/J N) atTop (𝓝 0):=by simp
lemma full_slot {J:ℕ→ℕ}{g:ℝ}(w:Window J g):Tendsto (fun N=>(J N:ℝ)/J N) atTop (𝓝 1):=by
 apply tendsto_const_nhds.congr'
 filter_upwards [w.charge.eventually (eventually_gt_atTop (0:ℝ))] with N j using (div_self j.ne').symm
lemma subwindow {J b:ℕ→ℕ}{g x:ℝ}(w:Window J g)(hx:0<x)
 (hr:Tendsto (fun N=>(b N:ℝ)/J N) atTop (𝓝 x)):Window b (g*x^2):=by
 have jp:=w.charge.eventually (eventually_gt_atTop (0:ℝ))
 constructor
 · apply (hr.pos_mul_atTop hx w.charge).congr'
   filter_upwards [jp] with N j;change (b N:ℝ)/J N*J N=(b N:ℝ);field_simp
 · apply (w.genus.mul (hr.pow 2)).congr'
   filter_upwards [jp] with N j;change (J N:ℝ)^2/N*((b N:ℝ)/J N)^2=(b N:ℝ)^2/N
   field_simp [j.ne']
lemma norm_window {J:ℕ→ℕ}{g:ℝ}(w:Window J g)(hg:0<g):
 Tendsto (fun N=>normFactor N (J N)) atTop (𝓝 (S g)):=by
 have a:=window_ladder (b:=J) w (fun _=>le_rfl) (full_slot w)
 have b:=window_ladder (b:=fun _=>0) (x:=0) w (fun _=>Nat.zero_le _) (by simpa using (zero_slot (J:=J)))
 have h:= (a.sub b).div ((head_ratio w).mul w.genus) (by rw [one_mul];exact hg.ne')
 rw [show g*(1-1/2)=g/2 by ring,show g*(0-1/2)=-g/2 by ring,one_mul] at h
 apply h.congr';filter_upwards [eventually_gt_atTop 0,w.charge.eventually (eventually_gt_atTop (0:ℝ))] with N n j
 exact (two_packets n (show 0<J N by exact_mod_cast j)).symm
lemma complement_slot(Q R:ℕ→ℕ){g x:ℝ}(w:Window (fun N=>Q N+R N) g)
 (h:Tendsto (fun N=>(Q N:ℝ)/(Q N+R N)) atTop (𝓝 x)):
 Tendsto (fun N=>(R N:ℝ)/(Q N+R N)) atTop (𝓝 (1-x)):=by
 apply (h.const_sub 1).congr'
 filter_upwards [w.charge.eventually (eventually_gt_atTop (0:ℝ))] with N j
 push_cast at j;change 1-(Q N:ℝ)/(Q N+R N)=(R N:ℝ)/(Q N+R N);field_simp [j.ne'];ring
lemma four_exp(g x:ℝ):exp (g*(1-1/2))-exp (g*((1-x)-1/2))-exp (g*(x-1/2))+exp (g*(0-1/2))=
 (exp (g*x/2)-exp (-(g*x)/2))*(exp (g*(1-x)/2)-exp (-(g*(1-x))/2)):=by
 let a:=g*x/2;let b:=g*(1-x)/2
 rw [show g*(1-1/2)=a+b by unfold a b;ring,show g*((1-x)-1/2)=(-a)+b by unfold a b;ring,
   show g*(x-1/2)=a+(-b) by unfold a b;ring,show g*(0-1/2)=(-a)+(-b) by unfold a b;ring,
   exp_add,exp_add,exp_add,exp_add]
 unfold a b;rw [show -(g*x/2)=-(g*x)/2 by ring,show -(g*(1-x)/2)=-(g*(1-x))/2 by ring];ring
theorem bare_window(Q R:ℕ→ℕ){g x:ℝ}(w:Window (fun N=>Q N+R N) g)(hg:0<g)(hx:0<x)(hy:x<1)
 (hq:∀N,0<Q N)(hr:∀N,0<R N)(h:Tendsto (fun N=>(Q N:ℝ)/(Q N+R N)) atTop (𝓝 x)):
 Tendsto (fun N=>bareFactor N (Q N) (R N)) atTop (𝓝 (S (g*x)*S (g*(1-x)))):=by
 let J:=fun N=>Q N+R N
 have hxq:Tendsto (fun N=>(Q N:ℝ)/J N) atTop (𝓝 x):=by simpa [J] using h
 have hcomp:=complement_slot Q R w h
 have hxr:Tendsto (fun N=>(R N:ℝ)/J N) atTop (𝓝 (1-x)):=by simpa [J] using hcomp
 have a:=window_ladder (J:=J) (b:=J) w (fun _=>le_rfl) (full_slot w)
 have b:=window_ladder (J:=J) (b:=R) w (fun N=>by unfold J;omega) hxr
 have c:=window_ladder (J:=J) (b:=Q) w (fun N=>by unfold J;omega) hxq
 have d:=window_ladder (J:=J) (b:=fun _=>0) (x:=0) w (fun _=>Nat.zero_le _) (by simpa using (zero_slot (J:=J)))
 have den:=(((head_ratio w).mul (w.genus.pow 2)).mul hxq).mul hxr
 have hy':0<1-x:=by linarith
 have L:=(((a.sub b).sub c).add d).div den (by positivity)
 have v:(exp (g*(1-1/2))-exp (g*((1-x)-1/2))-exp (g*(x-1/2))+exp (g*(0-1/2)))/
   (1*g^2*x*(1-x))=S (g*x)*S (g*(1-x)):=by
   rw [four_exp,S,S];field_simp [hg.ne',hx.ne',hy'.ne'] <;> ring
 rw [v] at L
 apply L.congr';filter_upwards [eventually_gt_atTop 0] with N n
 exact (four_packets n (hq N) (hr N)).symm
theorem normalized_window(Q R:ℕ→ℕ){g x:ℝ}(w:Window (fun N=>Q N+R N) g)(hg:0<g)(hx:0<x)(hy:x<1)
 (hq:∀N,0<Q N)(hr:∀N,0<R N)(h:Tendsto (fun N=>(Q N:ℝ)/(Q N+R N)) atTop (𝓝 x)):
 Tendsto (fun N=>unitFactor N (Q N) (R N)) atTop (𝓝 (unitCurve g x)):=by
 have hy':0<1-x:=by linarith
 have q:=subwindow w hx (b:=Q) (by simpa using h)
 have r:=subwindow w hy' (b:=R) (by simpa using complement_slot Q R w h)
 have s1:=norm_window q (by positivity)
 have s2:=norm_window r (by positivity)
 have s3:=norm_window w hg
 have den:=((s1.mul s2).mul s3).sqrt
 have hp:0<S (g*x^2)*S (g*(1-x)^2)*S g:=mul_pos (mul_pos (pos_S (by positivity)) (pos_S (by positivity))) (pos_S hg)
 have L:=(bare_window Q R w hg hx hy hq hr h).div den (sqrt_pos.mpr hp).ne'
 apply L.congr';filter_upwards [eventually_gt_atTop 0] with N n
 exact (unit_packets n (hq N) (hr N)).symm
end AdS5CFT4.Protected.ExtremeTrace.BMN
#print axioms AdS5CFT4.Protected.ExtremeTrace.BMN.normalized_window
