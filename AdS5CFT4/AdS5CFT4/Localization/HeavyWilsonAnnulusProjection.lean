import AdS5CFT4.Localization.HeavyWilsonRectangleRank
import AdS5CFT4.Localization.SemicircleLoop
/-! Mathematical comparison with the selected LLM annulus labels:
the one-axis projection of a literal uniform two-dimensional
annular area measure (radii 2√μ and 2√(μ+1)) is exactly the
difference of the two Wigner semicircles. This is not an
identification of a classical F1 saddle or all quantum LLM states. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace AdS5CFT4.Localization.HeavyWilsonRectangle

abbrev plane:Measure (ℝ×ℝ):=(volume:Measure ℝ).prod volume
def disc(c:ℝ):Set (ℝ×ℝ):={p|p.1^2+p.2^2≤4*c}
theorem disc_closed(c:ℝ):IsClosed (disc c):=isClosed_le (by fun_prop) continuous_const
theorem disc_compact{c:ℝ}(C:0<c):IsCompact (disc c):=by
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (disc_closed c) (t:=
      disc c) (s:=Icc (-2*sqrt c) (2*sqrt c)×ˢ Icc (-2*sqrt c) (2*sqrt c))
  intro p P
  have N:sqrt c^2=c:=sq_sqrt C.le
  have X:p.1^2≤4*c:=by unfold disc at P;dsimp at P;nlinarith [sq_nonneg p.2]
  have Y:p.2^2≤4*c:=by unfold disc at P;dsimp at P;nlinarith [sq_nonneg p.1]
  have T:0≤2*sqrt c:=by positivity
  constructor
  · simpa [neg_mul] using (abs_le.mp ((sq_le_sq₀ (abs_nonneg p.1) T).mp (by rw [sq_abs];nlinarith only [N,X])))
  · simpa [neg_mul] using (abs_le.mp ((sq_le_sq₀ (abs_nonneg p.2) T).mp (by rw [sq_abs];nlinarith only [N,Y])))

def planeWeight(c s:ℝ)(p:ℝ×ℝ):ℝ:=(disc c).indicator (fun p↦exp (s*p.1)) p
theorem plane_i{c:ℝ}(C:0<c)(s:ℝ):Integrable (planeWeight c s) plane:=by
  unfold planeWeight
  apply (integrable_indicator_iff (disc_closed c).measurableSet).mpr
  apply ContinuousOn.integrableOn_compact (disc_compact C)
  fun_prop
theorem slice{c:ℝ}(C:0<c)(x:ℝ)(H:x^2≤4*c):
    {y:ℝ|(x,y)∈disc c}=Icc (-sqrt (4*c-x^2)) (sqrt (4*c-x^2)):=by
  have V:0≤4*c-x^2:=sub_nonneg.mpr H
  ext y
  change x^2+y^2≤4*c ↔ y∈Icc (-sqrt (4*c-x^2)) (sqrt (4*c-x^2))
  rw [mem_Icc,←abs_le,←sq_le_sq₀ (abs_nonneg y) (sqrt_nonneg _),sq_abs,sq_sqrt V]
  constructor <;> intro H <;> linarith
theorem sliceIntegral{c:ℝ}(C:0<c)(s x:ℝ):
    (∫y:ℝ,planeWeight c s (x,y))=2*sqrt (4*c-x^2)*exp (s*x):=by
  by_cases H:x^2≤4*c
  · have E:(fun y:ℝ↦planeWeight c s (x,y))=(Icc (-sqrt (4*c-x^2)) (sqrt (4*c-x^2))).indicator (fun _↦exp (s*x)):=by
      funext y
      unfold planeWeight
      simp only [Set.indicator]
      have F:y∈Icc (-sqrt (4*c-x^2)) (sqrt (4*c-x^2))↔(x,y)∈disc c:=by rw [←slice C x H];rfl
      by_cases V:(x,y)∈disc c <;> simp [V,F]
    rw [E,integral_indicator measurableSet_Icc,integral_const]
    simp [Real.volume_Icc,Measure.real,ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_le_self (sqrt_nonneg _))),smul_eq_mul]
    ring
  · have E:(fun y:ℝ↦planeWeight c s (x,y))=0:=by
      funext y
      have N:(x,y)∉disc c:=by intro P;exact H (by change x^2+y^2≤4*c at P;nlinarith)
      simp [planeWeight,N]
    rw [E,sqrt_eq_zero_of_nonpos (by linarith :4*c-x^2≤0)]
    simp

theorem disc_projection{c:ℝ}(C:0<c)(s:ℝ):
    (∫p,planeWeight c s p∂plane) = ∫x:ℝ,2*sqrt (4*c-x^2)*exp (s*x):=by
  rw [integral_prod _ (plane_i C s)]
  simp_rw [sliceIntegral C s]

#print axioms disc_projection
end AdS5CFT4.Localization.HeavyWilsonRectangle
