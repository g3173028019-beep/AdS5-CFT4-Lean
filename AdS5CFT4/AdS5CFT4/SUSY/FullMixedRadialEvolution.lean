import AdS5CFT4.SUSY.AllRankPhysicalEigenbasis
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Actual finite-color radial one-loop evolution

The physical input is the leading-log conformal RG equation in
a selected finite homogeneous closed marked-letter sector.
Subtract the common bare dimension; in scaling time t=loop
coupling × radial log, the generator is the genuine H₂.
The true measured positive Fock eigenbasis, including unstable
rank trace-null removal, is used rather than a formal trace metric.
-/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixedRadial
open FullMixed Finset StableColor
open scoped BigOperators Classical ComplexConjugate
variable {K L N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def evolution (F:ι→Mix K L N)(E:ι→ℝ)(t:ℝ)(v:Mix K L N) : Mix K L N :=
  ∑ i, ((Real.exp (-t*E i):ℂ)*gram (F i) v) • F i

def weight (F:ι→Mix K L N)(v:Mix K L N)(i:ι):ℝ:=
  Complex.normSq (gram (F i) v)

def readout (F:ι→Mix K L N)(E:ι→ℝ)(v:Mix K L N)(t:ℝ):ℝ:=
  ∑ i, weight F v i*Real.exp (-t*E i)

lemma gram_evolve (F:ι→Mix K L N)(E:ι→ℝ)
    (O:∀i j,gram (F i) (F j)=if i=j then 1 else 0)
    (t:ℝ)(v:Mix K L N)(i:ι):
    gram (F i) (evolution F E t v)=(Real.exp (-t*E i):ℂ)*gram (F i) v := by
  change gramRight (F i) (∑ j,((Real.exp (-t*E j):ℂ)*gram (F j) v)•F j)=_
  simp only [map_sum,map_smul,gramRight,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
  simp [O,eq_comm]

theorem actual_semigroup (F:ι→Mix K L N)(E:ι→ℝ)
    (O:∀i j,gram (F i) (F j)=if i=j then 1 else 0)
    (s t:ℝ)(v:Mix K L N):
    evolution F E s (evolution F E t v)=evolution F E (s+t) v := by
  change (∑ i,((Real.exp (-s*E i):ℂ)*gram (F i) (evolution F E t v)) • F i)=_
  simp_rw [gram_evolve F E O]
  conv_rhs => unfold evolution
  apply sum_congr rfl
  intro i _
  rw [show -(s+t)*E i= -s*E i + -t*E i by ring,Real.exp_add,Complex.ofReal_mul]
  congr 1
  ring

theorem actual_zero (F:ι→Mix K L N)(E:ι→ℝ)(v:Mix K L N)
    (V:v=∑ i,gram (F i) v • F i) :
    evolution F E 0 v=v := by
  unfold evolution
  simpa using V.symm

lemma actual_generator (h:LPair K L→LPair K L→ℂ)
    (F:ι→Mix K L N)(E:ι→ℝ)(D:∀i,H h (F i)=(E i:ℂ) • F i)
    (v:Mix K L N)(t:ℝ):
    H h (evolution F E t v)=∑ i,
      ((Real.exp (-t*E i):ℂ)*gram (F i) v*(E i:ℂ)) • F i := by
  unfold evolution
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_smul,D,smul_smul]

theorem actual_measured_readout (F:ι→Mix K L N)(E:ι→ℝ)
    (v:Mix K L N)(t:ℝ):gram v (evolution F E t v)=(readout F E v t:ℂ):=by
  unfold readout
  push_cast
  change gramRight v (∑ i,((Real.exp (-t*E i):ℂ)*gram (F i) v) • F i)=_
  simp only [map_sum,map_smul,gramRight,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
  apply sum_congr rfl
  intro i hi
  rw [←gram_hermitian (F i) v]
  unfold weight
  rw [mul_assoc]
  change (Real.exp (-t*E i):ℂ)*(gram (F i) v * conj (gram (F i) v))=_
  rw [Complex.mul_conj,Complex.ofReal_exp]
  push_cast
  ring

theorem readout_positive (F:ι→Mix K L N)(E:ι→ℝ)(v:Mix K L N)
    (V:v=∑ i,gram (F i) v • F i)(hv:v≠0)(t:ℝ):
    0<readout F E v t := by
  have W:∃i,gram (F i) v≠0 := by
    by_contra H
    push_neg at H
    apply hv
    rw [V]
    simp [H]
  obtain ⟨i,hi⟩:=W
  refine sum_pos' (fun j hj=>mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le)
    ⟨i,mem_univ _,mul_pos (Complex.normSq_pos.mpr hi) (Real.exp_pos _)⟩

theorem actual_physical_evolution {K L N m:ℕ}
    (h:LPair K L→LPair K L→ℂ)(hh:spinHerm h):
    ∃ F:Fin (Module.finrank ℂ (TraceQuot K L N m))→Mix K L N,
      ∃ E:Fin (Module.finrank ℂ (TraceQuot K L N m))→ℝ,
        (∀i,F i∈wordSpan K L N m∧∀a b:Fin N,G a b (F i)=0) ∧
        (∀s t v,evolution F E s (evolution F E t v)=evolution F E (s+t) v) ∧
        (∀v:Mix K L N,(v∈wordSpan K L N m∧∀a b:Fin N,G a b v=0)→
          evolution F E 0 v=v ∧
          (v≠0→∀t,0<readout F E v t) ∧
          (∀t,gram v (evolution F E t v)=(readout F E v t:ℂ)) ∧
          (∀t,H h (evolution F E t v)=∑ i,
            ((Real.exp (-t*E i):ℂ)*gram (F i) v*(E i:ℂ)) • F i)) := by
  obtain ⟨F,E,P,O,D,A,V⟩:=StableColor.full_physical_eigenbasis (N:=N) (m:=m) h hh
  refine ⟨F,E,P,actual_semigroup F E O,?_⟩
  intro v hv
  exact ⟨actual_zero F E v (V v hv),
    fun nz=>readout_positive F E v (V v hv) nz,actual_measured_readout F E v,
    actual_generator h F E D v⟩

#print axioms actual_physical_evolution
end AdS5CFT4.SUSY.FullMixedRadial
