import AdS5CFT4.Perturbative.SpinEulerLagrange
import Mathlib.MeasureTheory.Integral.Prod

/-! # Removing only the actual endpoint terms in the effective variation

On a finite slow-time slab and one periodic spatial interval, the temporal
Berry boundary term vanishes for endpoint-fixed variations and the
Dirichlet flux cancels at the identified spatial seam. Fubini and both
one-dimensional fundamental theorems are applied to the actual first jets.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open MeasureTheory Set Filter Finset
open scoped Interval
set_option linter.unusedSimpArgs false

def slab (T : ℝ) (f : ℝ→ℝ→ℝ) := ∫ t in 0..T,∫ x in 0..1,f t x

theorem slab_plus (T : ℝ) (a b : ℝ→ℝ→ℝ) (ca : Continuous a.uncurry) (cb : Continuous b.uncurry) :
    slab T (fun t x=>a t x+b t x)=slab T a+slab T b := by
  have ia : ∀ t,Continuous (a t):=fun t=> ca.comp (continuous_const.prodMk continuous_id)
  have ib : ∀ t,Continuous (b t):=fun t=> cb.comp (continuous_const.prodMk continuous_id)
  simp only [slab,intervalIntegral.integral_add ((ia _).intervalIntegrable 0 1) ((ib _).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ca 0 1).intervalIntegrable 0 T)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cb 0 1).intervalIntegrable 0 T)

theorem no_endpoint (T : ℝ) (a b da db : ℝ→ℝ→ℝ) (ca : Continuous da.uncurry) (cb : Continuous db.uncurry)
    (Dt : ∀ t x,HasDerivAt (fun s=>a s x) (da t x) t)
    (Dx : ∀ t x,HasDerivAt (fun s=>b t s) (db t x) x)
    (ends : ∀ x,a T x=a 0 x) (seam : ∀ t,b t 1=b t 0) :
    slab T da=0 ∧ slab T db=0 := by
  have P : IntegrableOn da.uncurry (uIoc 0 T ×ˢ uIoc 0 1) := by
    apply (ca.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  have it (x : ℝ) : (∫ t in 0..T,da t x)=0 := by
    have c : Continuous (fun t=>da t x) := ca.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>Dt t x) (c.intervalIntegrable 0 T),ends,sub_self]
  have ix (t : ℝ) : (∫ x in 0..1,db t x)=0 := by
    have c : Continuous (db t) := cb.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>Dx t x) (c.intervalIntegrable 0 1),seam,sub_self]
  constructor
  · rw [slab,intervalIntegral_intervalIntegral_swap P];simp [it]
  · simp [slab,ix]

theorem integrated_variation (T : ℝ) (a b da db bulk variation : ℝ→ℝ→ℝ)
    (ca : Continuous da.uncurry) (cb : Continuous db.uncurry) (cg : Continuous bulk.uncurry)
    (Dt : ∀ t x,HasDerivAt (fun s=>a s x) (da t x) t) (Dx : ∀ t x,HasDerivAt (fun s=>b t s) (db t x) x)
    (ends : ∀ x,a T x=a 0 x) (seam : ∀ t,b t 1=b t 0)
    (point : ∀ t x,variation t x-da t x+db t x=bulk t x) : slab T variation=slab T bulk := by
  have E:=no_endpoint T a b da db ca cb Dt Dx ends seam
  have f : variation = fun t x=>bulk t x+(da t x+ -db t x) := by funext t x;linear_combination point t x
  have minus : slab T (fun t x=> -db t x)= -(slab T db) :=by simp [slab]
  rw [f,slab_plus T bulk (fun t x=>da t x + -db t x) cg (ca.add cb.neg),slab_plus T da (fun t x=> -db t x) ca cb.neg,minus,E.1,E.2];ring

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.integrated_variation
