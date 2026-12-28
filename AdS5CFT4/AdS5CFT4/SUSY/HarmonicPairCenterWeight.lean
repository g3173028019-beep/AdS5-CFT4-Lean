import AdS5CFT4.SUSY.HarmonicPairPhaseBasis
/-! Actual per-site central count of the original two-site
occupation basis, including b particle-hole sign. The physical
value is a−b+c=2 at EACH site (C=1−(a−b+c)/2). -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical

def bSign (s : Bool) (q : Bool×BI) : ℤ :=
  if s=q.1 then match q.2 with | .inl _ => 1 | .inr _ => -1 else 0
def fSign (s : Bool) (q : Bool×Fin 4) : ℤ := if s=q.1 then 1 else 0
def weightExp (s : Bool) (o : Occ) : ℤ :=
  (∑ q ∈ o.1.support,bSign s q * (o.1 q:ℤ)) +
    ∑ k : Fin o.2.card,fSign s (readFer o.2 k)

private lemma prod_two_zpow {I : Type*} (u : Finset I) (f : I→ℤ) :
  (∏ i∈u,(2:ℂ)^(f i))=(2:ℂ)^(∑ i∈u,f i) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih => rw [prod_insert ha,sum_insert ha,ih,zpow_add₀ (by norm_num: (2:ℂ)≠0)]

lemma bos_factor (s : Bool) (q : Bool×BI) (n : ℕ) :
    bPhase 2 s q^n=(2:ℂ)^(bSign s q*(n:ℤ)) := by
  obtain ⟨t,i⟩:=q
  cases i <;> by_cases h:s=t <;> simp [bPhase,bSign,siteFactor,h,zpow_neg,inv_pow]

lemma ferm_factor (s : Bool) (q : Bool×Fin 4) :
    fPhase 2 s q=(2:ℂ)^fSign s q := by
  by_cases h:s=q.1 <;> simp [fPhase,fSign,siteFactor,h]

theorem actual_weight (s : Bool) (o : Occ) :
    centerPhase 2 s (basis o) = (2:ℂ)^(weightExp s o) • basis o := by
  rw [centerPhase,actual_phase_diagonal,bWeight,fWeight]
  simp_rw [bos_factor,ferm_factor,prod_two_zpow]
  rw [weightExp,zpow_add₀ (by norm_num:(2:ℂ)≠0)]

lemma weight_eq_four_iff (m : ℤ) : (2:ℂ)^m=4 ↔ m=2 := by
  have H : (2:ℂ)^(2:ℤ)=4 := by norm_num
  rw [←H]
  constructor
  · intro h
    have hR : (2:ℝ)^m=(2:ℝ)^(2:ℤ) := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_zpow,Complex.ofReal_ofNat] using h
    exact zpow_right_injective₀ (by norm_num:0<(2:ℝ)) (by norm_num:(2:ℝ)≠1) hR
  · intro h; rw [h]

#print axioms actual_weight
#print axioms weight_eq_four_iff
end AdS5CFT4.SUSY.HarmonicPair
