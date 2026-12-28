import AdS5CFT4.SUSY.BPSBound
import Mathlib.Tactic.Module

/-! # Half versus quarter shortening, with genuine SU(4) Dynkin weights
A different subset of the same realized supercharges gives 2(E-J₀₃), where
J₀₃ is exactly the sum of the three SU(4) simple coroots. Consequently a
weight [q,p,q] has quarter-shortening energy 2q+p, while the half-shortening
energy would be q+p. For positive q the two conditions cannot coincide. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.BPS
abbrev FourRoots := Fin 2 × Fin 2

def four (a : FourRoots) : Roots := (a.1,a.2,if a.1=0 then 1 else 0)
def h0 : SMat := diagEntry (fP 0)-diagEntry (fP 1)
def h1 : SMat := diagEntry (fP 1)-diagEntry (fM 0)
def h2 : SMat := diagEntry (fM 0)-diagEntry (fM 1)
def charge03 : SMat := diagEntry (fP 0)-diagEntry (fM 1)

theorem four_distinct : Function.Injective four := by
  intro a b e
  exact congrArg (fun t : Roots ↦ (t.1,t.2.1)) e

theorem q_cartan : ∑ i:FourRoots, ac (four i)=(2:ℂ) • (energy-charge03) := by
  simp only [FourRoots,Fintype.sum_prod_type,Fin.sum_univ_two,ac_formula,energy,charge03]
  norm_num [four,ts,fs,sg,smul_sub,smul_smul]
  module

theorem coroot03 : charge03=h0+h1+h2 := by simp only [charge03,h0,h1,h2]; abel
theorem half_coroot : charge=(1/2:ℂ) • (h0+(2:ℂ) • h1+h2) := by
  simp only [charge,Fin.sum_univ_two,h0,h1,h2]
  module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (R : RadialRepresentation V)

/-- These are eigenvalue assumptions on the actual three diagonal simple
coroot matrices. No value of the conformal energy appears in this definition. -/
def Labels (v : V) (a b c : ℕ) : Prop :=
  R.op h0 v=(a:ℂ) • v ∧ R.op h1 v=(b:ℂ) • v ∧ R.op h2 v=(c:ℂ) • v

theorem weight03 {v : V} {a b c : ℕ} (h : Labels R v a b c) :
    R.op charge03 v=(↑((a:ℝ)+b+c):ℂ) • v := by
  rw [coroot03,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,h.1,h.2.1,h.2.2]
  push_cast; module

theorem weight_half {v : V} {a b c : ℕ} (h : Labels R v a b c) :
    R.op charge v=(↑(((a:ℝ)+2*b+c)/2):ℂ) • v := by
  rw [half_coroot,map_smul,LinearMap.smul_apply,map_add,map_add,map_smul,LinearMap.add_apply,
    LinearMap.add_apply,LinearMap.smul_apply,h.1,h.2.1,h.2.2]
  push_cast; module

theorem qpq_weight {v : V} {q p : ℕ} (h : Labels R v q p q) :
    R.op charge03 v=(↑(2*(q:ℝ)+p):ℂ) • v ∧ R.op charge v=(↑((q:ℝ)+p):ℂ) • v := by
  constructor
  · rw [weight03 R h,show (q:ℝ)+p+q=2*q+p by ring]
  · rw [weight_half R h,show ((q:ℝ)+2*p+q)/2=q+p by ring]

/-- A representation-theoretic sharp bound and saturation test for a weight
of the type of a [q,p,q] scalar highest weight. This does not construct
an interacting primary or assert existence/multiplicity for given gauge rank. -/
theorem quarter_shortening {v : V} (hv : v≠0) {q p : ℕ} {Δ : ℝ}
    (h : Labels R v q p q) (energyEig : R.op energy v=(Δ:ℂ) • v) :
    2*(q:ℝ)+p≤Δ ∧
    (Δ=2*(q:ℝ)+p ↔ ∀i:FourRoots, R.op (raising (four i)) v=0 ∧ R.op (partner (four i)) v=0) := by
  have j := (qpq_weight R h).1
  exact ⟨family_bound R four charge03 (s:=2) (by norm_num) (by simpa using q_cartan) hv energyEig j,
    family_short R four charge03 (s:=2) (by norm_num) (by simpa using q_cartan) hv energyEig j⟩

theorem half_on_qpq {v : V} (hv : v≠0) {q p : ℕ} {Δ : ℝ}
    (h : Labels R v q p q) (energyEig : R.op energy v=(Δ:ℂ) • v) :
    Δ=(q:ℝ)+p ↔ ∀i:Roots, R.op (raising i) v=0 ∧ R.op (partner i) v=0 :=
  short_iff R hv energyEig (qpq_weight R h).2

/-- Positive outer Dynkin label forces a genuine separation: four pairs may
annihilate but all eight cannot. When q=0, the two tests are equivalent. -/
theorem nonhalf_if_outer {v : V} (hv : v≠0) {q p : ℕ} {Δ : ℝ}
    (h : Labels R v q p q) (hq : 0<q) (energyEig : R.op energy v=(Δ:ℂ) • v) :
    ¬ (∀i:Roots, R.op (raising i) v=0 ∧ R.op (partner i) v=0) := by
  intro hs
  have hh := (half_on_qpq R hv h energyEig).mpr hs
  have bound := (quarter_shortening R hv h energyEig).1
  have hp : 0<(q:ℝ) := by exact_mod_cast hq
  linarith

theorem outer_zero_enhancement {v : V} (hv : v≠0) {p : ℕ} {Δ : ℝ}
    (h : Labels R v 0 p 0) (energyEig : R.op energy v=(Δ:ℂ) • v) :
    (∀i:FourRoots, R.op (raising (four i)) v=0 ∧ R.op (partner (four i)) v=0) ↔
    (∀i:Roots, R.op (raising i) v=0 ∧ R.op (partner i) v=0) := by
  rw [← (quarter_shortening R hv h energyEig).2,← half_on_qpq R hv h energyEig]
  simp

#print axioms quarter_shortening
#print axioms nonhalf_if_outer
#print axioms outer_zero_enhancement
end AdS5CFT4.SUSY.Super.BPS
