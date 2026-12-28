import AdS5CFT4.Gauge.CAChargedClock

/-! The actual two-sided WDW bulk density over the two varying
triangular interior pieces, up to time-independent pieces.
The WDW patch geometry is as Fig.18 and eqs.4.20–4.23 of
Carmi et al. arXiv:1709.10184, with flat boundary speed one and
unit coordinate spatial volume. Here it is evaluated using the
original RN-AdS5 metric and canonical Maxwell normalization.
The moving endpoint terms vanish exactly by the two null clocks. -/
noncomputable section
namespace AdS5CFT4.Gauge.CACharged
open Real Set Filter MeasureTheory
open scoped Interval Topology

def K (L G a r:ℝ):ℝ:=(-8*r^3/L^2+4*a^2/(3*r^3))/(16*π*G*L^3)
def A (L G a r:ℝ):ℝ:=(-2*r^4/L^2-2*a^2/(3*r^2))/(16*π*G*L^3)
def B (L G u v a b r:ℝ):ℝ:=∫s in b..r,tort L u v a b s*K L G a s
def Arel (L G a b r:ℝ):ℝ:=A L G a r-A L G a b

theorem actual_A {L G a r:ℝ}(hr:0<r):HasDerivAt (A L G a) (K L G a r) r:=by
  have P:=((hasDerivAt_id' r).fun_pow 4).const_mul (-2/L^2)
  have Q:=((hasDerivAt_const r (2*a^2/3)).div ((hasDerivAt_id' r).fun_pow 2)
    (pow_ne_zero 2 hr.ne'))
  have E:A L G a=(fun x:ℝ=>((-2/L^2)*x^4-(2*a^2/3)/x^2)/(16*π*G*L^3)):=by funext x;unfold A;ring
  rw [E]
  unfold K
  apply (((P.fun_sub Q).div_const (16*π*G*L^3))).congr_deriv
  field_simp [hr.ne']
  ring

theorem K_cont (L G a:ℝ){r:ℝ}(hr:0<r):ContinuousAt (K L G a) r:=by
  unfold K
  exact (((continuousAt_id.pow 3).const_mul (-8)).div_const _ |>.add
    (continuousAt_const.div (((continuousAt_id.pow 3).const_mul 3)) (by change 3*r^3≠0;positivity))).div_const _

theorem K_int (L G a:ℝ){p q:ℝ}(hp:0<p)(hq:0<q):
    IntervalIntegrable (K L G a) MeasureTheory.volume p q:=by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  have pos:0<s:= (lt_min hp hq).trans_le hs.1
  exact (K_cont L G a pos).continuousWithinAt

theorem actual_K_integral (L G a:ℝ){p q:ℝ}(hp:0<p)(hq:0<q):
    (∫s in p..q,K L G a s)=A L G a q-A L G a p:=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs=>actual_A ((lt_min hp hq).trans_le hs.1)) (K_int L G a hp hq)

theorem actual_B {L G u v a b r:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v)(hr:r∈Ioo u v):
    HasDerivAt (B L G u v a b) (tort L u v a b r*K L G a r) r:=by
  have C (s:ℝ)(hs:s∈Ioo u v):ContinuousAt (fun s=>tort L u v a b s*K L G a s) s:=
    (actual_tort hL hu ha hb hs).continuousAt.mul (K_cont L G a (hu.trans hs.1))
  have J:IntervalIntegrable (fun s=>tort L u v a b s*K L G a s) MeasureTheory.volume b r:=by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    exact (C s ((convex_Ioo u v).ordConnected.uIcc_subset hb hr hs)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right J
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo C r hr) (C r hr)

def bulkChange (L G u v a b ci co t i o:ℝ):ℝ:=
  (t-2*co)*Arel L G a b o-(t+2*ci)*Arel L G a b i+
    2*(B L G u v a b o+B L G u v a b i)

theorem true_bulk_rate {L G u v a b ci co t i o:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v)(hi:i∈Ioo u v)(ho:o∈Ioo u v)
    {Mi Mo:ℝ→ℝ}{wi wo:ℝ}(i0:Mi t=i)(o0:Mo t=o)
    (Di:HasDerivAt Mi wi t)(Do:HasDerivAt Mo wo t)
    (meet_i:tort L u v a b i=ci+t/2)(meet_o:tort L u v a b o=co-t/2):
    HasDerivAt (fun t=>bulkChange L G u v a b ci co t (Mi t) (Mo t))
      (A L G a o-A L G a i) t:=by
  have Bi:=actual_B (G:=G) hL hu ha hb hi
  have Bo:=actual_B (G:=G) hL hu ha hb ho
  have Ai:HasDerivAt (Arel L G a b) (K L G a i) i:=
    (actual_A (L:=L) (G:=G) (a:=a) (hu.trans hi.1)).sub_const _
  have Ao:HasDerivAt (Arel L G a b) (K L G a o) o:=
    (actual_A (L:=L) (G:=G) (a:=a) (hu.trans ho.1)).sub_const _
  rw [←i0] at Bi Ai
  rw [←o0] at Bo Ao
  unfold bulkChange
  apply (((((hasDerivAt_id' t).sub_const (2*co)).fun_mul (Ao.comp t Do)).fun_sub
    (((hasDerivAt_id' t).add_const (2*ci)).fun_mul (Ai.comp t Di))).fun_add
      (((Bo.comp t Do).fun_add (Bi.comp t Di)).const_mul 2)).congr_deriv
  rw [i0,o0,meet_i,meet_o]
  simp only [Function.comp_apply,i0,o0]
  unfold Arel
  ring

#print axioms actual_K_integral
#print axioms true_bulk_rate
end AdS5CFT4.Gauge.CACharged
