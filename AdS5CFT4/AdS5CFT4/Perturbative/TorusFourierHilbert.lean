import AdS5CFT4.Perturbative.TorusWorldsheetModes
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual normalized coordinate torus as a measured square
with opposite edges (null boundary). The world-sheet modes
give an orthonormal family in its genuine L² space, not an
abstract assumed set of oscillators. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

abbrev unitCell : Measure ℝ:=volume.restrict (Ioc 0 1)
def cell : Measure (ℝ×ℝ):=unitCell.prod unitCell
instance : IsFiniteMeasure unitCell:=by infer_instance
instance : IsFiniteMeasure cell:=by unfold cell;infer_instance

abbrev Labels:=Fin 2→ℤ
def wave(k:Labels)(p:ℝ×ℝ):ℂ:=mode (k 1) (k 0) p.1 p.2

theorem wave_norm(k:Labels)(p:ℝ×ℝ):‖wave k p‖=1:=by
  unfold wave mode
  rw [norm_mul,char_unit_norm,char_unit_norm,mul_one]

theorem wave_measurable(k:Labels):Measurable (wave k):=by
  unfold wave mode character
  fun_prop

theorem wave_memLp(k:Labels)(p:ℝ≥0∞):MemLp (wave k) p cell:=
  MemLp.of_bound (wave_measurable k).aestronglyMeasurable 1 (ae_of_all _ fun x=>(wave_norm k x).le)

theorem wave_integrable(k:Labels):Integrable (wave k) cell:=
  memLp_one_iff_integrable.mp (wave_memLp k 1)

def waveLp(k:Labels):Lp ℂ 2 cell:=(wave_memLp k 2).toLp (wave k)

theorem wave_integral(k:Labels):
    (∫p, wave k p ∂cell)=if k=0 then 1 else 0:=by
  have I:=wave_integrable k
  rw [cell,integral_prod _ I]
  change (∫u:ℝ in Ioc 0 1,∫v:ℝ in Ioc 0 1,mode (k 1) (k 0) u v)=_
  simp_rw [←intervalIntegral.integral_of_le zero_le_one,mode_mean]
  have E:((k 1,k 0)=(0,0))↔k=0:=by
    constructor
    · intro h
      funext i
      have A:=Prod.mk.inj h
      fin_cases i <;> simp [A.1,A.2]
    · intro h
      simp [h]
  simp only [E]

theorem wave_point_inner(k l:Labels)(p:ℝ×ℝ):
    inner ℂ (wave k p) (wave l p)=wave (l-k) p:=by
  rw [RCLike.inner_apply']
  unfold wave
  simp only [mode_formula,←Complex.exp_conj,←Complex.exp_add, map_mul,map_sub,
    map_intCast,Complex.conj_ofReal,Complex.conj_I,map_ofNat,Pi.sub_apply,Int.cast_sub]
  congr 1
  ring

theorem wave_inner(k l:Labels):
    inner ℂ (waveLp k) (waveLp l)=if k=l then 1 else 0:=by
  rw [MeasureTheory.L2.inner_def]
  have E:(fun p=>inner ℂ (waveLp k p) (waveLp l p))=ᵐ[cell] wave (l-k):=by
    filter_upwards [MemLp.coeFn_toLp (wave_memLp k 2),MemLp.coeFn_toLp (wave_memLp l 2)] with p h1 h2
    change (waveLp k : ℝ×ℝ→ℂ) p=wave k p at h1
    change (waveLp l : ℝ×ℝ→ℂ) p=wave l p at h2
    rw [h1,h2,wave_point_inner]
  rw [integral_congr_ae E,wave_integral]
  by_cases h:k=l <;> simp [h,sub_eq_zero,eq_comm]

theorem wave_orthonormal:Orthonormal ℂ waveLp:=
  orthonormal_iff_ite.mpr wave_inner
#print axioms wave_orthonormal
end AdS5CFT4.Perturbative.Torus
