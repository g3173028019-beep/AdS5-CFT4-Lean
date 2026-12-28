import AdS5CFT4.Localization.SurfaceBubbleStringGram
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Exact finite-interval calibration of the reduced actual
F1 area functional, within the once-wrapped equivariant
worldsheet ansatz. No claim about arbitrary 10d worldsheets. -/
noncomputable section
open Real Set Finset MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.SurfaceBubbleString

theorem projection_le(d u:Fin 3 → ℝ)(D:sqLength d=1):
    dot d u ≤ speed u:=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin 3)) d u
  change (dot d u)^2 ≤ sqLength d*sqLength u at H
  rw [D,one_mul,←speed_sq] at H
  exact (le_of_sq_le_sq H (speed_nonneg u))

theorem speed_cont:Continuous speed:=by
  unfold speed sqLength
  fun_prop

def length(u:ℝ → Fin 3 → ℝ):ℝ:=∫t in (0:ℝ)..1,speed (u t)

theorem actual_projection_bound(p u:ℝ → Fin 3 → ℝ)(C:Continuous u)
    (D:∀t∈Icc (0:ℝ) 1,∀i:Fin 3,HasDerivAt (fun s=>p s i) (u t i) t)
    (d:Fin 3 → ℝ)(U:sqLength d=1):
    ∑i,d i*(p 1 i-p 0 i) ≤ length u:=by
  have E(i:Fin 3):Continuous (fun t:ℝ=>d i*u t i):=
    continuous_const.mul ((continuous_apply i).comp C)
  have H:(∫t in (0:ℝ)..1,dot d (u t))=∑i,d i*(p 1 i-p 0 i):=by
    unfold dot
    rw [integral_finsetSum (fun i _=>(E i).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t T=>D t (by
      rw [Set.uIcc_of_le zero_le_one] at T;exact T) i) (((continuous_apply i).comp C).intervalIntegrable 0 1)
  rw [←H]
  unfold length
  apply integral_mono_on zero_le_one
  · exact (show Continuous (fun t:ℝ=>dot d (u t)) by unfold dot;fun_prop).intervalIntegrable _ _
  · exact (speed_cont.comp C).intervalIntegrable _ _
  · intro t _
    exact projection_le d (u t) U

def displacement(p q:Fin 3 → ℝ):Fin 3 → ℝ:=fun i=>q i-p i
def line(p q:Fin 3 → ℝ)(t:ℝ):Fin 3 → ℝ:=fun i=>p i+t*(q i-p i)
def unit(d:Fin 3 → ℝ):Fin 3 → ℝ:=fun i=>d i/speed d

theorem unit_sq(d:Fin 3 → ℝ)(D:speed d ≠ 0):sqLength (unit d)=1:=by
  unfold sqLength unit
  simp_rw [div_pow,←sum_div]
  change sqLength d/speed d^2=1
  rw [←speed_sq,div_self (pow_ne_zero _ D)]

theorem projected_distance(d:Fin 3 → ℝ)(D:speed d ≠ 0):
    dot (unit d) d=speed d:=by
  unfold dot unit
  have E(i:Fin 3):d i/speed d*d i=(d i)^2/speed d:=by ring
  simp_rw [E,←sum_div]
  change sqLength d/speed d=speed d
  rw [←speed_sq,pow_two,mul_div_cancel_right₀ _ D]

theorem length_nonneg(u:ℝ → Fin 3 → ℝ):0 ≤ length u:=by
  unfold length
  exact integral_nonneg_of_forall zero_le_one (fun t=>speed_nonneg (u t))

theorem actual_minimum(p u:ℝ → Fin 3 → ℝ)(C:Continuous u)
    (D:∀t∈Icc (0:ℝ) 1,∀i:Fin 3,HasDerivAt (fun s=>p s i) (u t i) t):
    speed (displacement (p 0) (p 1)) ≤ length u:=by
  by_cases H:speed (displacement (p 0) (p 1))=0
  · rw [H];exact length_nonneg u
  · have E:=actual_projection_bound p u C D (unit (displacement (p 0) (p 1))) (unit_sq _ H)
    change dot (unit (displacement (p 0) (p 1))) (displacement (p 0) (p 1)) ≤ length u at E
    rw [projected_distance _ H] at E
    exact E

theorem line_derivative(p q:Fin 3 → ℝ)(t:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>line p q t i) (displacement p q i) t:=by
  unfold line displacement
  simpa using (((hasDerivAt_id t).mul_const (q i-p i)).const_add (p i))

theorem line_endpoints(p q:Fin 3 → ℝ):line p q 0=p∧line p q 1=q:=by
  constructor <;> ext i <;> simp [line]

theorem line_saturates(p q:Fin 3 → ℝ):
    length (fun _=>displacement p q)=speed (displacement p q):=by
  simp [length]

#print axioms actual_projection_bound
#print axioms actual_minimum
#print axioms line_saturates
end AdS5CFT4.Localization.SurfaceBubbleString
