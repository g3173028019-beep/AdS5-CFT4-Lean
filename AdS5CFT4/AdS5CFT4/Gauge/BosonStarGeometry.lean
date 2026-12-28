import AdS5CFT4.Moduli.SphereSTUOneFrame
/-! Unit AdS5 radius. Original round S³ Einstein geometry with independent
lapse F and redshift d, NOT restricted to constant mass Schwarzschild.
Reuse the measured quaternion-frame curvature of the original metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.BosonStar
open Real Filter Set AdS5CFT4.Moduli STU.Ix
open scoped Topology

def U(F d:ℝ→ℝ)(r:ℝ):ℝ:=log (F r)/2-d r
def V(F:ℝ→ℝ)(r:ℝ):ℝ:= -log (F r)/2
def W(r:ℝ):ℝ:=log r
def Uj(F F1 d1:ℝ→ℝ)(r:ℝ):ℝ:=F1 r/(2*F r)-d1 r
def Vj(F F1:ℝ→ℝ)(r:ℝ):ℝ:= -F1 r/(2*F r)
def Wj(r:ℝ):ℝ:=1/r
def Ujj(F F1 F2 d2 r:ℝ):ℝ:=F2/(2*F)-F1^2/(2*F^2)-d2
def Vjj(F F1 F2:ℝ):ℝ:= -F2/(2*F)+F1^2/(2*F^2)

theorem actual_log_first {F F1 d d1:ℝ→ℝ}{r:ℝ}
    (fp:0<F r)(rp:0<r)(f:HasDerivAt F (F1 r) r)(h:HasDerivAt d (d1 r) r):
    HasDerivAt (U F d) (Uj F F1 d1 r) r ∧
      HasDerivAt (V F) (Vj F F1 r) r ∧ HasDerivAt W (Wj r) r:=by
  have l:=f.log fp.ne'
  refine ⟨?_,?_,?_⟩
  · convert (l.div_const 2).sub h using 1
    · rfl
    · unfold Uj;ring
  · convert l.neg.div_const 2 using 1
    · rfl
    · unfold Vj;ring
  · change HasDerivAt Real.log (1/r) r
    simpa [one_div] using Real.hasDerivAt_log rp.ne'

theorem actual_log_second {F F1 d1:ℝ→ℝ}{r F2 d2:ℝ}
    (fp:0<F r)(rp:0<r)(f:HasDerivAt F (F1 r) r)
    (f1:HasDerivAt F1 F2 r)(h:HasDerivAt d1 d2 r):
    HasDerivAt (Uj F F1 d1) (Ujj (F r) (F1 r) F2 d2 r) r ∧
      HasDerivAt (Vj F F1) (Vjj (F r) (F1 r) F2) r ∧
      HasDerivAt Wj (-1/r^2) r:=by
  have l:=f1.div (f.const_mul 2) (mul_ne_zero (by norm_num) fp.ne')
  refine ⟨?_,?_,?_⟩
  · convert l.sub h using 1
    · rfl
    · unfold Ujj;field_simp [fp.ne'] <;>ring
  · convert l.neg using 1
    · funext x;simp [Vj,neg_div]
    · unfold Vjj;field_simp [fp.ne'] <;>ring
  · convert (hasDerivAt_const r (1:ℝ)).div (hasDerivAt_id' r) rp.ne' using 1
    · rfl
    · ring

def g(F d r:ℝ):STU.Ix→STU.Ix→ℝ
  | t,t=> -F*exp (-2*d)
  | STU.Ix.r,STU.Ix.r=>1/F
  | x i,x j=>if i=j then r^2 else 0
  | _,_=>0

theorem actual_metric {F d r:ℝ}(fp:0<F)(rp:0<r)(i j:STU.Ix):
    STU.metric (log F/2-d) (-log F/2) (log r) i j=g F d r i j:=by
  have tE:exp (2*(log F/2-d))=F*exp (-2*d):=by
    rw [show 2*(log F/2-d)=log F + (-2*d) by ring,exp_add,exp_log fp]
  have rE:exp (2*(-log F/2))=1/F:=by
    rw [show 2*(-log F/2)= -log F by ring,exp_neg,exp_log fp,one_div]
  have wE:exp (2*log r)=r^2:=by rw [show 2*log r=log r+log r by ring,exp_add,exp_log rp];ring
  cases i <;>cases j <;>simp [STU.metric,g,tE,rE,wE]

def temp(F F1 F2 d1 d2 r:ℝ):ℝ:=
   -F*d1^2+3*F*d1/r+F*d2+3*F1*d1/2-3*F1/(2*r)-F2/2
def rad(F F1 F2 d1 d2 r:ℝ):ℝ:=temp F F1 F2 d1 d2 r-3*F*d1/r
def sphere(F F1 d1 r:ℝ):ℝ:=(2*(1-F)-r*F1+r*F*d1)/r^2

lemma temp_log {F F1 F2 d1 d2 r:ℝ}(fp:0<F)(rp:0<r):
    F*STU.temporal (F1/(2*F)-d1) (-F1/(2*F)) (1/r) (Ujj F F1 F2 d2 r)=temp F F1 F2 d1 d2 r:=by
  unfold STU.temporal Ujj temp
  field_simp [fp.ne',rp.ne'] <;>ring
lemma rad_log {F F1 F2 d1 d2 r:ℝ}(fp:0<F)(rp:0<r):
    F*STU.radial (F1/(2*F)-d1) (-F1/(2*F)) (1/r) (Ujj F F1 F2 d2 r) (-1/r^2)=rad F F1 F2 d1 d2 r:=by
  unfold STU.radial Ujj rad temp
  field_simp [fp.ne',rp.ne'] <;>ring
lemma sphere_log {F F1 d1 r:ℝ}(fp:0<F)(rp:0<r):
    F*STU.spatial (F1/(2*F)-d1) (-F1/(2*F)) (1/r) (-1/r^2)+2/r^2=sphere F F1 d1 r:=by
  unfold STU.spatial sphere
  field_simp [fp.ne',rp.ne'] <;>ring

theorem actual_original_ricci {F F1 F2 d d1 d2:ℝ→ℝ}{z:ℝ}
    (rp:0<z)(fp:0<F z)
    (nf:∀ᶠ r in 𝓝 z,HasDerivAt F (F1 r) r ∧ HasDerivAt d (d1 r) r ∧ 0<F r)
    (f:HasDerivAt F (F1 z) z)(h:HasDerivAt d (d1 z) z)
    (f1:HasDerivAt F1 (F2 z) z)(h1:HasDerivAt d1 (d2 z) z)
    (i j:STU.Ix):
    SphereSTUOne.ricciFrame (U F d) (V F) W z i j=g (F z) (d z) z i j*
      (match i with
       | t=>temp (F z) (F1 z) (F2 z) (d1 z) (d2 z) z
       | STU.Ix.r=>rad (F z) (F1 z) (F2 z) (d1 z) (d2 z) z
       | x _=>sphere (F z) (F1 z) (d1 z) z):=by
  obtain ⟨u,v,w⟩:=actual_log_first fp rp f h
  obtain ⟨u1,v1,w1⟩:=actual_log_second fp rp f f1 h1
  have N:∀ᶠ r in 𝓝 z,HasDerivAt (U F d) (Uj F F1 d1 r) r ∧
      HasDerivAt (V F) (Vj F F1 r) r ∧ HasDerivAt W (Wj r) r:=
    (nf.and (eventually_gt_nhds rp)).mono fun r q=>actual_log_first q.1.2.2 q.2 q.1.1 q.1.2.1
  have e:exp (-2*V F z)=F z:=by unfold V;rw [show -2*(-log (F z)/2)=log (F z) by ring,exp_log fp]
  rw [SphereSTUOne.actual_round_correction u v w,STU.actual_Ricci N u v w u1 v1 w1,STU.normalized_Ricci,e]
  have T:=temp_log (F1:=F1 z) (F2:=F2 z) (d1:=d1 z) (d2:=d2 z) fp rp
  have R:=rad_log (F1:=F1 z) (F2:=F2 z) (d1:=d1 z) (d2:=d2 z) fp rp
  have S:=sphere_log (F1:=F1 z) (d1:=d1 z) fp rp
  rw [show STU.metric (U F d z) (V F z) (W z) i j=g (F z) (d z) z i j from actual_metric fp rp i j]
  unfold Uj Vj Wj
  cases i <;>cases j <;>simp only [g,SphereSTUOne.roundCorrection]
  all_goals try ring
  all_goals try (rw [←T];ring)
  all_goals try (rw [←R];ring)
  split_ifs with E
  · rw [←S];field_simp [rp.ne'] <;>ring
  · ring

#print axioms actual_original_ricci
end AdS5CFT4.Gauge.BosonStar
