import AdS5CFT4.SUSY.PolarizationIdeal
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # The full symmetric traceless polarization space from the BPS source cone
The evaluations are actual covariant tensors on the degree-k polynomial shell.
Their algebraic span (finite sums, no closure) is *exactly* the entire
traceless subspace, by the homogeneous vanishing ideal and finite duality. -/
noncomputable section
namespace AdS5CFT4.SUSY.Polarized
open MvPolynomial
open AdS5CFT4.Protected.KK.Polarization (Axis P radiusSq radiusSq_hom Shell metricInsert tracelessTensors shell_rank)
open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra

def atSource (k : ℕ) (Y : Source) : Module.Dual ℂ (Shell k) :=
  (aeval Y : P →ₐ[ℂ] ℂ).toLinearMap.comp (homogeneousSubmodule Axis ℂ k).subtype

@[simp] theorem atSource_apply {k : ℕ} (Y : Source) (p : Shell k) : atSource k Y p=eval Y (p:P) := by
  simp [atSource]

def nullSpan (k : ℕ) : Submodule ℂ (Module.Dual ℂ (Shell k)) :=
  Submodule.span ℂ (Set.range (fun Y : {Y : Source // dot6 Y Y=0} ↦ atSource k Y.val))

theorem nullSpan_annihilates_iff {k : ℕ} (p : Shell k) :
    p∈(nullSpan k).dualCoannihilator ↔ ∀Y : Source, dot6 Y Y=0 → eval Y (p:P)=0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h Y hY
    exact (atSource_apply Y p) ▸ h (atSource k Y) (Submodule.subset_span ⟨⟨Y,hY⟩,rfl⟩)
  · intro h f hf
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨Y,rfl⟩:=hx; simpa only [atSource_apply] using h Y.val Y.property
    | zero => rfl
    | add x y _ _ hx hy => simp [hx,hy]
    | smul c x _ hx => simp [hx]

theorem metric_range_iff {k : ℕ} (p : Shell (k+2)) :
    p∈LinearMap.range (metricInsert k) ↔ radiusSq∣(p:P) := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.val,mul_comm _ _⟩
  · rintro ⟨q,hq⟩
    let A := homogeneousSubmodule Axis ℂ
    refine ⟨DirectSum.decompose A q k,Subtype.ext ?_⟩
    change (DirectSum.decompose A q k:P)*radiusSq=(p:P)
    rw [← DirectSum.coe_decompose_mul_add_of_right_mem A (i:=k) (j:=2) (a:=q) (b:=radiusSq) radiusSq_hom,
      ← mul_comm radiusSq q, ← hq]
    exact DirectSum.decompose_of_mem_same A p.property

theorem nullSpan_coann (k : ℕ) : (nullSpan (k+2)).dualCoannihilator=LinearMap.range (metricInsert k) := by
  ext p
  rw [nullSpan_annihilates_iff,vanishes_iff_radius_dvd,metric_range_iff]

/-- Every symmetric traceless tensor is a finite linear combination of
evaluation at complex null sources, not simply a tensor of the correct count. -/
theorem nullSpan_eq_traceless (k : ℕ) : nullSpan (k+2)=tracelessTensors k := by
  letI : Module.Finite ℂ (Shell (k+2)) :=
    Module.finite_of_finrank_pos (by rw [shell_rank]; exact Nat.choose_pos (by omega))
  rw [tracelessTensors, ← nullSpan_coann]
  exact Subspace.dualCoannihilator_dualAnnihilator_eq.symm

#print axioms metric_range_iff
#print axioms nullSpan_eq_traceless
end AdS5CFT4.SUSY.Polarized
