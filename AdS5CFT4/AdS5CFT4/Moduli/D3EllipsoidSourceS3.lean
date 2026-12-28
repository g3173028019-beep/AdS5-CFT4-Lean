import AdS5CFT4.Moduli.D3EllipsoidRadius
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! Positive continuous D3 source from the actual round S³:
push the four coordinates by sqrt(a_i), pad two zero axes.
This includes degenerate 1-,2-,3-axis projections. The source law
is a positive probability measure; the full arbitrary-point Green
identity is a separate issue. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid.Source4
open Real Set Finset MeasureTheory Metric
open scoped ENNReal
abbrev E4:=EuclideanSpace ℝ (Fin 4)
abbrev S3:=sphere (0:E4) 1
abbrev A4:=Fin 4→ℝ

def area:Measure S3:=(volume:Measure E4).toSphere
theorem area_real:area.real univ=2*π^2:=by
  rw [area,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (show Module.finrank ℝ E4=2*2 by simp [E4]) _ _]
  norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^2/2)]
  <;> ring

theorem area_univ:area univ=ENNReal.ofReal (2*π^2):=by
  have H:area univ≠⊤:=(measure_ne_top ((volume:Measure E4).toSphere) _)
  rw [←area_real,Measure.real,ENNReal.ofReal_toReal H]

def weight:Measure S3:=ENNReal.ofReal (1/(2*π^2)) • area
theorem weight_mass:weight univ=1:=by
  rw [weight,Measure.smul_apply,smul_eq_mul,area_univ,←ENNReal.ofReal_mul (by positivity)]
  have H:2*π^2≠0:=by positivity
  rw [one_div,inv_mul_cancel₀ H,ENNReal.ofReal_one]

def axes(a:A4):R6:=Fin.append a (fun _:Fin 2=>0)
def source(a:A4)(u:S3):R6:=Fin.append (fun i:Fin 4=>sqrt (a i)*u.val i) (fun _:Fin 2=>0)
theorem source_measurable(a:A4):Measurable (source a):=by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.addCases (m:=4) (n:=2) ?_ ?_ i
  · intro j
    simp only [source,Fin.append_left]
    exact (continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _:Fin 4=>ℝ) j).comp continuous_subtype_val)).measurable
  · intro j
    simpa [source] using (measurable_const (a:=(0:ℝ)) : Measurable (fun _:S3=>0))

def sourceLaw(a:A4):Measure R6:=weight.map (source a)
theorem source_probability(a:A4):IsProbabilityMeasure (sourceLaw a):=by
  constructor
  rw [sourceLaw,Measure.map_apply (source_measurable a) MeasurableSet.univ,preimage_univ,weight_mass]
theorem sphere_unit(u:S3):∑ i:Fin 4,(u.val i)^2=1:=by
  have h:=mem_sphere_zero_iff_norm.mp u.property
  simpa only [h,one_pow,Real.norm_eq_abs,sq_abs] using EuclideanSpace.norm_sq_eq u.val |>.symm

theorem source_two_zero(a:A4)(u:S3)(j:Fin 2):source a u (Fin.natAdd 4 j)=0:=by simp [source]
theorem source_cap(a:A4)(an:∀i,0≤a i)(u:S3):
    (∑i:Fin 4,(source a u (Fin.castAdd 2 i))^2/a i)≤1:=by
  rw [←sphere_unit u]
  apply sum_le_sum
  intro i _
  rw [source,Fin.append_left,mul_pow,sq_sqrt (an i)]
  by_cases h:a i=0
  · simp [h,sq_nonneg]
  · rw [mul_comm, mul_div_cancel_right₀ _ h]

def quad (b:A4)(x:E4):ℝ:=∑i:Fin 4,b i*(x i)^2
theorem quad_smul(b:A4)(r:ℝ)(u:E4):quad b (r • u)=r^2*quad b u:=by
  unfold quad
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  change b i*(r*u i)^2=_
  ring

theorem quad_pos_sphere {b:A4}(bp:∀i,0<b i)(u:S3):0<quad b u.val:=by
  have J:∃i,(u.val i)^2>0:=by
    by_contra! h
    have H:∑i:Fin 4,(u.val i)^2≤0:=sum_nonpos fun i _=>h i
    rw [sphere_unit u] at H
    norm_num at H
  obtain ⟨j,hj⟩:=J
  unfold quad
  exact sum_pos' (fun i _=>mul_nonneg (bp i).le (sq_nonneg _)) ⟨j,mem_univ _,mul_pos (bp j) hj⟩
theorem quad_continuous(b:A4):Continuous (quad b):=by
  unfold quad
  apply continuous_finsetSum;intro i _
  exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _:Fin 4=>ℝ) i).pow 2)

#print axioms source_probability
#print axioms source_cap
#print axioms quad_pos_sphere
end AdS5CFT4.Moduli.Ellipsoid.Source4
