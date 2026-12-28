import AdS5CFT4.SUSY.HarmonicPairCenterWeight
import AdS5CFT4.SUSY.HarmonicPairDiagonalFilter
/-! Actual C=0 projection on each physical N=4 singleton site.
The projected angular integrand is thus supersymmetric pointwise,
independently of an angular integration/normalization prescription. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical

def physProject (s : Bool) : PairOp :=
  diagOp basis (fun o=>if weightExp s o=2 then 1 else 0)
def physical : PairOp := physProject false*physProject true

lemma phase_diag (s : Bool) : centerPhase 2 s=diagOp basis (fun o=>(2:ℂ)^weightExp s o) :=
  diag_eq basis _ _ (actual_weight s)

lemma actual_single_filter (s : Bool) :
    physProject s=diagOp basis ((fun z:ℂ=>if z=4 then 1 else 0) ∘ (fun o=>(2:ℂ)^weightExp s o)) := by
  unfold physProject
  congr 1
  funext o
  simp [weight_eq_four_iff]

theorem physical_single_commutes (s : Bool) (i j : SI) :
    physProject s*totalE i j = totalE i j*physProject s := by
  rw [actual_single_filter]
  apply filter_commutes
  rw [←phase_diag]
  exact center_global 2 (by norm_num) s i j

theorem physical_commutes (i j : SI) :
    physical*totalE i j = totalE i j*physical := by
  unfold physical
  rw [mul_assoc,physical_single_commutes true,←mul_assoc,physical_single_commutes false,mul_assoc]

theorem physical_basis (o : Occ) :
    physical (basis o)=if weightExp false o=2 ∧ weightExp true o=2 then basis o else 0 := by
  change physProject false (physProject true (basis o)) = _
  simp only [physProject,diag_basis,map_smul]
  by_cases h:weightExp false o=2 <;> by_cases k:weightExp true o=2 <;> simp [h,k]

theorem physical_idempotent : physical*physical=physical := by
  apply basis.ext
  intro o
  change physical (physical (basis o)) = physical (basis o)
  by_cases h:weightExp false o=2 ∧ weightExp true o=2
  · rw [physical_basis,if_pos h,physical_basis,if_pos h]
  · rw [physical_basis,if_neg h,map_zero]

/-- Every angular point of the original identity-subtracted
two-site rotation projected to physical occupation. The angular
measure/normalization may then be applied in a finite coefficient
representation; no claim of an unconstrained infinite integral. -/
def angular (θ : ℝ) : PairOp := physical*(1-T θ)*physical

private lemma commute_sub_one {A : Type*} [Ring A] (t x : A) (h : Commute t x) :
    Commute (1-t) x := Commute.sub_left (Commute.one_left x) h

theorem actual_projected_angular_commutes (θ : ℝ) (i j : SI) :
    angular θ * totalE i j = totalE i j * angular θ := by
  have hp : Commute physical (totalE i j) := physical_commutes i j
  have ht : Commute (T θ) (totalE i j) := actual_global_bilinear θ i j
  have hb : Commute (1-T θ) (totalE i j) := commute_sub_one (A:=PairOp) (T θ) (totalE i j) ht
  exact (hp.mul_left hb).mul_left hp

#print axioms physical_basis
#print axioms physical_idempotent
#print axioms actual_projected_angular_commutes
end AdS5CFT4.SUSY.HarmonicPair
