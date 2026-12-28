import AdS5CFT4.SUSY.IntegratedRadialWideReference
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
/-! True omitted ordinary long-block angular/descendant cells at
arbitrary finite coupling, bounded by the new crossing reference.
The positive expansion and physical crossing are the same input
as before; the new bound is uniform on the wide integration
region and accounts for arbitrary spin signs. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real Filter Set PositiveCrossing RadialAngular
open scoped Topology Classical

def wideOmittedCell{ι:Type*}(d:ι→AngularDatum)(R:AngularCell ι→Prop)(r η:ℝ)(p:AngularCell ι):ℝ:=
 if R p then angCell d r p*angular p.2 (arccos η) else 0
def wideOmittedLong{ι:Type*}(d:ι→AngularDatum)(R:AngularCell ι→Prop)(r η:ℝ):ℝ:=
 ∑'p,wideOmittedCell d R r η p
lemma wide_ang_scale {ι:Type*}(d:ι→AngularDatum){r:ℝ}(hr:0<r)(p:AngularCell ι):
 angCell d r p=(r/wideHigh)^(cellEnergy (baseData d) p.1)*angCell d wideHigh p:=by
 unfold angCell
 rw [div_rpow hr.le wideHigh_pos.le]
 field_simp [(rpow_pos_of_pos wideHigh_pos _).ne']
lemma wide_omitted_atom_bound{ι:Type*}(d:ι→AngularDatum)(R:AngularCell ι→Prop)
    {r η E:ℝ}(hr:0<r)(hR:r≤wideHigh)
    (energy:∀p,R p→E+4≤cellEnergy (baseData d) p.1)(p:AngularCell ι):
 ‖wideOmittedCell d R r η p‖≤(r/wideHigh)^(E+4)*angCell d wideHigh p:=by
 have Q:0<r/wideHigh:=div_pos hr wideHigh_pos
 have P:r/wideHigh≤1:=(div_le_one wideHigh_pos).2 hR
 unfold wideOmittedCell
 by_cases h:R p
 · rw [if_pos h,norm_mul,Real.norm_of_nonneg (angCell_nonneg d hr.le p),wide_ang_scale d hr]
   have A:=actual_angular_bound p.2 (arccos η)
   calc _≤(r/wideHigh)^(cellEnergy (baseData d) p.1)*angCell d wideHigh p:=by
          apply mul_le_of_le_one_right (by positivity [angCell_nonneg d wideHigh_pos.le p])
          exact A
        _≤_:=mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge Q P (energy p h))
          (angCell_nonneg d wideHigh_pos.le p)
 · rw [if_neg h,norm_zero]
   exact mul_nonneg (rpow_nonneg Q.le _) (angCell_nonneg d wideHigh_pos.le p)
theorem wide_omitted_absolute{ι:Type*}(d:ι→AngularDatum)(w:∀i,WideRead (d i).toDatum)(c:ℝ)
    (cross:HasSum (fun i=>weight (d i).toDatum*wideKernel (w i).low (w i).high) (wideShortSource c))
    (R:AngularCell ι→Prop){r η E:ℝ}(hr:0<r)(hR:r≤wideHigh)
    (energy:∀p,R p→E+4≤cellEnergy (baseData d) p.1):
 Summable (fun p=>‖wideOmittedCell d R r η p‖)∧
 ‖wideOmittedLong d R r η‖≤(r/wideHigh)^(E+4)*(15000*wideShortSource c):=by
 obtain ⟨H,B⟩:=wide_reference_angular_cells d w c cross
 have P:=H.mul_left ((r/wideHigh)^(E+4))
 have A:Summable (fun p=>‖wideOmittedCell d R r η p‖):=
   Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (wide_omitted_atom_bound d R hr hR energy) P
 refine ⟨A,?_⟩
 calc
   _≤∑'p,‖wideOmittedCell d R r η p‖:=norm_tsum_le_tsum_norm A
   _≤∑'p,(r/wideHigh)^(E+4)*angCell d wideHigh p:=A.tsum_le_tsum (wide_omitted_atom_bound d R hr hR energy) P
   _=(r/wideHigh)^(E+4)*(∑'p,angCell d wideHigh p):=by rw [tsum_mul_left]
   _≤_:=mul_le_mul_of_nonneg_left B (rpow_nonneg (by positivity [wideHigh_pos]) _)
lemma wide_omitted_cell_cont{ι:Type*}(d:ι→AngularDatum)(R:AngularCell ι→Prop)(p:AngularCell ι):
 Continuous (fun z:ℝ×ℝ=>wideOmittedCell d R z.1 z.2 p):=by
 unfold wideOmittedCell
 by_cases h:R p
 · simp only [if_pos h,angCell]
   have H:Continuous (fun z:ℝ×ℝ=>z.1^(cellEnergy (baseData d) p.1)):=
     (Real.continuous_rpow_const (by linarith [energy_ge_six (baseData d) p.1])).comp continuous_fst
   exact (continuous_const.mul H).mul ((angular_cont p.2).comp (Real.continuous_arccos.comp continuous_snd))
 · simpa [h] using (continuous_const : Continuous (fun _ : ℝ×ℝ=>(0:ℝ)))
lemma wide_omitted_measurable{ι:Type*}[Countable ι](d:ι→AngularDatum)(R:AngularCell ι→Prop):
 Measurable (fun z:ℝ×ℝ=>wideOmittedLong d R z.1 z.2):=by
 unfold wideOmittedLong
 exact Measurable.tsum (fun p=>(wide_omitted_cell_cont d R p).measurable)

#print axioms wide_omitted_absolute
#print axioms wide_omitted_measurable
end AdS5CFT4.SUSY.IntegratedRadial
