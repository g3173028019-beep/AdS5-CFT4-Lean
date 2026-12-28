import AdS5CFT4.Gauge.CAChargedBulk

/-! Actual measured varying WDW bulk piece in the selected symmetric
two-horizon eternal branch. The fixed reference radius b is between
the horizons, and the exterior/fixed patches are time-independent.
The algebraic primitive evaluated in CAChargedBulk is here bound
back to the literal original Einstein–Maxwell spacetime density.
-/
noncomputable section
namespace AdS5CFT4.Gauge.CACharged
open Real Set MeasureTheory
open scoped Interval

def bulkRaw (L G u v a H b ci co t i o:ℝ):ℝ:=
  (∫r in b..o,(t-2*co+2*tort L u v a b r)*bulkDensity L G (mass L u v) a H r)+
  ∫r in i..b,(t+2*ci-2*tort L u v a b r)*bulkDensity L G (mass L u v) a H r

theorem B_int {L G u v a b r:ℝ}(hL:0<L)(hu:0<u)(ha:a^2=chargeSq L u v)
    (hb:b∈Ioo u v)(hr:r∈Ioo u v):
    IntervalIntegrable (fun s=>tort L u v a b s*K L G a s) MeasureTheory.volume b r:=by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  have hs':s∈Ioo u v:=(convex_Ioo u v).ordConnected.uIcc_subset hb hr hs
  exact ((actual_tort hL hu ha hb hs').continuousAt.mul (K_cont L G a (hu.trans hs'.1))).continuousWithinAt

theorem true_bulk_patch {L G u v a H b ci co t i o:ℝ}(hL:0<L)(hG:0<G)(hu:0<u)
    (ha:a^2=chargeSq L u v)(hb:b∈Ioo u v)(hi:i∈Ioo u v)(ho:o∈Ioo u v):
    bulkRaw L G u v a H b ci co t i o=bulkChange L G u v a b ci co t i o:=by
  have pos (s:ℝ)(hs:s∈Ioo u v):0<s:=hu.trans hs.1
  have E (r:ℝ)(hr:r∈uIcc b o):
      (t-2*co+2*tort L u v a b r)*bulkDensity L G (mass L u v) a H r=
        (t-2*co)*K L G a r+2*(tort L u v a b r*K L G a r):=by
    rw [actual_bulk_density hL hG (pos r ((convex_Ioo u v).ordConnected.uIcc_subset hb ho hr))]
    unfold K
    ring
  have F (r:ℝ)(hr:r∈uIcc i b):
      (t+2*ci-2*tort L u v a b r)*bulkDensity L G (mass L u v) a H r=
        (t+2*ci)*K L G a r-2*(tort L u v a b r*K L G a r):=by
    rw [actual_bulk_density hL hG (pos r ((convex_Ioo u v).ordConnected.uIcc_subset hi hb hr))]
    unfold K
    ring
  unfold bulkRaw
  rw [intervalIntegral.integral_congr E,intervalIntegral.integral_congr F,
    intervalIntegral.integral_add ((K_int L G a (pos b hb) (pos o ho)).const_mul _)
      ((B_int (G:=G) hL hu ha hb ho).const_mul _),
    intervalIntegral.integral_sub ((K_int L G a (pos i hi) (pos b hb)).const_mul _)
      ((B_int (G:=G) hL hu ha hb hi).symm.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [actual_K_integral L G a (pos b hb) (pos o ho),actual_K_integral L G a (pos i hi) (pos b hb)]
  rw [intervalIntegral.integral_symm (a:=b) (b:=i)]
  unfold bulkChange Arel B
  ring

#print axioms true_bulk_patch
end AdS5CFT4.Gauge.CACharged
