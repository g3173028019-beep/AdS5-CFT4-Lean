import AdS5CFT4.SUSY.PolarizedHarmonics
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Complete vanishing ideal of the physical complex null-source cone
A relation true for every complex half-BPS scalar polarization is exactly a
multiple of the quadratic trace contraction. The quadric's scheme has no
hidden multiplicity: any repeated irreducible factor would divide all six
linear gradient coordinates, which is impossible already for X₀ and X₁. -/
noncomputable section
namespace AdS5CFT4.SUSY.Polarized
open MvPolynomial
open AdS5CFT4.Protected.KK.Polarization (Axis P radiusSq radiusSq_ne)
open scoped Classical

theorem grad_radius (i : Axis) : pderiv i radiusSq=2*X i := by
  simp [radiusSq,map_sum,pderiv_pow,pderiv_X,Pi.single_apply,mul_ite]

theorem null_squarefree : Squarefree radiusSq := by
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero radiusSq_ne]
  intro p ip h
  obtain ⟨q,h⟩:=h
  have each (i : Axis) : p∣X i := by
    have d:=congrArg (pderiv i) h
    rw [grad_radius,pderiv_mul,pderiv_mul] at d
    have e : (2:P)*X i=p*((pderiv i p+pderiv i p)*q+p*pderiv i q) := by rw [d]; ring
    have two : (C (1/2:ℂ):P)*2=1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C (σ:=Axis)) (show (1/2:ℂ)*2=1 by norm_num)
    refine ⟨C (1/2:ℂ)*((pderiv i p+pderiv i p)*q+p*pderiv i q),?_⟩
    calc
      X i=(C (1/2:ℂ):P)*(2*X i) := by rw [← mul_assoc,two,one_mul]
      _ = _ := by rw [e]; ring
  have assoc := ip.associated_of_dvd (prime_X (R:=ℂ) (i:=(0:Axis))).irreducible (each 0)
  have bad : (X (0:Axis):P)∣X (1:Axis) := assoc.symm.dvd.trans (each 1)
  exact (by decide : (0:Axis)≠1) (X_dvd_X.mp bad)

def nullPoints : Set Source := {Y | dot6 Y Y=0}

theorem radius_evaluation (Y : Source) : eval Y radiusSq=dot6 Y Y := by
  simp [radiusSq,dot6,map_sum,pow_two]

private theorem zero_locus_radius :
    zeroLocus ℂ (Ideal.span ({radiusSq}:Set P))=nullPoints := by
  rw [zeroLocus_span]
  ext Y
  simp [nullPoints,aeval_eq_eval₂Hom,eval₂Hom_C_eq_bind₁,radiusSq,dot6,pow_two]

/-- Exact algebraic certificate for every vanishing relation, not a finite
sampling test over a selection of complex source vectors. -/
theorem vanishes_iff_radius_dvd (f : P) :
    (∀Y : Source, dot6 Y Y=0 → eval Y f=0) ↔ radiusSq∣f := by
  have rad : (Ideal.span ({radiusSq}:Set P)).IsRadical := isRadical_iff_span_singleton.mp null_squarefree.isRadical
  have ns := vanishingIdeal_zeroLocus_eq_radical (K:=ℂ) (Ideal.span ({radiusSq}:Set P))
  rw [zero_locus_radius,rad.radical] at ns
  calc
    _ ↔ f∈vanishingIdeal ℂ nullPoints := by
      change (∀Y : Source, dot6 Y Y=0 → eval Y f=0) ↔
        ∀Y∈nullPoints, aeval Y f=0
      simp [nullPoints]
    _ ↔ f∈(Ideal.span ({radiusSq}:Set P)) := by rw [ns]
    _ ↔ _ := Ideal.mem_span_singleton

#print axioms null_squarefree
#print axioms vanishes_iff_radius_dvd
end AdS5CFT4.SUSY.Polarized
