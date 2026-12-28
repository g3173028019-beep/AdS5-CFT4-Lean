import AdS5CFT4.Gauge.CAPlanarClock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Measured two-sided WDW bulk action change in late branch.
The actual missing triangular patch has coordinate time width
2(t_delta/2+r_*(r)-r_*(0)); t_delta is total boundary time after
the critical surface. The standard causal WDW patch identification
and time-independent UV subtraction are explicit geometric inputs.
The genuine moving-upper-boundary term vanishes at the null joint. -/
noncomputable section
namespace AdS5CFT4.Gauge.CAPlanar
open Real Set MeasureTheory Filter
open scoped Topology Interval

def upperTime (L H t r:ℝ):ℝ:=t/2+tort L H r
def lowerTime (L H t r:ℝ):ℝ:= -t/2-tort L H r
def patchWidth (L H t r:ℝ):ℝ:=upperTime L H t r-lowerTime L H t r

theorem genuine_radial_null {L H r:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(rh:r<H)(t:ℝ):
    HasDerivAt (upperTime L H t) (1/F L H r) r ∧
    HasDerivAt (lowerTime L H t) (-1/F L H r) r ∧
    -F L H r*(1/F L H r)^2+1/F L H r=0:=by
  have T:=actual_tortoise Lp Hp rp rh
  refine ⟨T.const_add _,?_,?_⟩
  · apply (T.const_sub (-t/2)).congr_deriv
    ring
  · field_simp [(f_inside Lp rp rh).ne]
    ring

theorem patch_width {L H r m t:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<r)(rM:r≤m)(mH:m<H)
    (meet:clock L H m=t):0≤patchWidth L H t r ∧ patchWidth L H t r=2*(t/2+tort L H r):=by
  have C:clock L H r≤clock L H m:=(clock_monotone Lp Hp).monotoneOn ⟨rp,rM.trans_lt mH⟩ ⟨rp.trans_le rM,mH⟩ rM
  rw [meet] at C
  unfold patchWidth upperTime lowerTime clock at *
  constructor <;> linarith

def weight (L H r:ℝ):ℝ:=r^3*tort L H r
def weightedPrimitive (L H r:ℝ):ℝ:=∫x in (0:ℝ)..r,weight L H x

theorem weight_cont {L H r:ℝ}(Hp:0<H)(h:r∈Ico 0 H):
    ContinuousAt (weight L H) r:=(continuousAt_id.pow 3).mul (tort_cont L Hp h)

theorem weight_int {L H m:ℝ}(Hp:0<H)(mp:0<m)(mh:m<H):
    IntervalIntegrable (weight L H) volume 0 m:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le mp.le]
  intro x hx
  exact (weight_cont Hp ⟨hx.1,hx.2.trans_lt mh⟩).continuousWithinAt

theorem actual_weight_primitive {L H m:ℝ}(Hp:0<H)(mp:0<m)(mh:m<H):
    HasDerivAt (weightedPrimitive L H) (weight L H m) m:=by
  have C:Measurable (weight L H):=by unfold weight tort; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (weight_int Hp mp mh)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter (weight_cont Hp ⟨mp.le,mh⟩)

def bulkChange (L H G t m:ℝ):ℝ:= -1/(π*G*L^5)*(t*m^4/8+weightedPrimitive L H m)

def bulkRaw (L H G t m:ℝ):ℝ:= ∫r in (0:ℝ)..m,
  2*(t/2+tort L H r)*(vol5 L r*(actualScalar L H r+12/L^2)/(16*π*G))

theorem true_bulk_integral {L H G m:ℝ}(Lp:0<L)(Hp:0<H)(mp:0<m)(mh:m<H)(Gp:0<G)(t:ℝ):
    bulkRaw L H G t m=bulkChange L H G t m:=by
  have E:EqOn (fun r:ℝ=>2*(t/2+tort L H r)*(vol5 L r*(actualScalar L H r+12/L^2)/(16*π*G)))
      (fun r=> -1/(π*G*L^5)*(t/2*r^3+weight L H r)) (uIcc 0 m):=by
    intro r hr
    rw [uIcc_of_le mp.le] at hr
    rcases hr.1.eq_or_lt with R0|R0
    · subst r; simp [vol5,weight]
    · dsimp only
      rw [EH_density Lp R0]
      unfold weight
      ring
  have I:IntervalIntegrable (fun x:ℝ=>t/2*x^3) volume 0 m:=
    ((continuous_id.pow 3).const_mul (t/2)).intervalIntegrable _ _
  rw [bulkRaw,intervalIntegral.integral_congr E,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add I (weight_int Hp mp mh),
    intervalIntegral.integral_const_mul,integral_pow]
  unfold bulkChange weightedPrimitive
  norm_num <;> try simp
  all_goals ring <;> simp

theorem actual_bulk_rate {L H G t m:ℝ}(Hp:0<H)(mp:0<m)(mh:m<H)
    {M:ℝ→ℝ}{v:ℝ}(hm:HasDerivAt M v t)(m0:M t=m)
    (meet:t/2+tort L H m=0):
    HasDerivAt (fun τ=>bulkChange L H G τ (M τ)) (-m^4/(8*π*G*L^5)) t:=by
  have C:=actual_weight_primitive (L:=L) Hp mp mh
  rw [←m0] at C
  have V:=(((hasDerivAt_id' t).mul (hm.fun_pow 4)).div_const 8).add (C.comp t hm)
  apply (V.const_mul (-1/(π*G*L^5))).congr_deriv
  rw [m0]
  unfold weight
  rw [show tort L H m= -t/2 by linarith]
  ring

#print axioms actual_weight_primitive
#print axioms true_bulk_integral
#print axioms actual_bulk_rate
end AdS5CFT4.Gauge.CAPlanar
