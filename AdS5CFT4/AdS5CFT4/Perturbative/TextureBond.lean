import AdS5CFT4.Perturbative.TransferDilatation
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The actual nearest-neighbor exchange on a fixed-occupation spin texture

The equal-spin projection matters at finite length: after fixing the subset
size, opposite occupations at two different sites are hypergeometric, not
independent Bernoulli variables. The calculation is a normalized spin-chain
expectation, not a claim that the projected texture is an exact eigenstate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Texture
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false
variable {α : Type*} [Fintype α] [DecidableEq α]

def slice (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) := (Finset.univ : Finset α).powersetCard k
def amp (χ : α→ℂ) (s : Finset α) : ℂ := ∏ i ∈ s,χ i
def flip (i j : α) (s : Finset α) := s.map (Equiv.swap i j).toEmbedding

theorem swap_amplitude (χ : α→ℂ) {i j : α} (hij : i≠j) {q : ℂ} (hq : q≠0)
    (hχ : χ j=q*χ i) (s : Finset α) :
    amp χ (flip i j s)=amp χ s*(if i∈s then q else 1)*(if j∈s then q⁻¹ else 1) := by
  have e (v : α) : χ (Equiv.swap i j v)=χ v*(if v=i then q else 1)*(if v=j then q⁻¹ else 1) := by
    by_cases a : v=i
    · subst v;simp [hij,hχ,mul_comm]
    · by_cases b : v=j
      · subst v;simp [a,hχ,hq,mul_assoc,mul_comm,mul_left_comm];field_simp
      · simp [Equiv.swap_apply_of_ne_of_ne a b,a,b]
  simp only [amp,flip,Finset.prod_map,Equiv.coe_toEmbedding,Function.comp_apply,e,Finset.prod_mul_distrib]
  simp

theorem unit_amp (χ : α→ℂ) (h : ∀ i,conj (χ i)*χ i=1) (s : Finset α) : conj (amp χ s)*amp χ s=1 := by
  simp [amp,←Finset.prod_mul_distrib,h]

theorem mismatch_count (k : ℕ) {i j : α} (ne : i≠j) :
    ((slice α (k+1)).filter (fun s=>i∈s ∧ j∉s)).card=(Fintype.card α-2).choose k := by
  let t:Finset α:=univ.erase j
  have h : ((slice α (k+1)).filter (fun s=>i∈s∧j∉s))=(t.powersetCard (k+1)).filter ({i}⊆·) := by
    ext s
    simp [slice,t,Finset.subset_erase,Finset.mem_powersetCard,and_left_comm,and_assoc,and_comm]
  rw [h,Finset.card_filter_powersetCard_subset]
  · simp [t,Finset.card_erase_of_mem,Nat.sub_sub]
  · simp [t,ne]
  · simp

def localGram (χ : α→ℂ) (i j : α) (k : ℕ) :=
  ∑ s ∈ slice α k,conj (amp χ s)*(amp χ s-amp χ (flip i j s))

/-- The scalar matrix element of 1−P_ij is computed from the amplitudes before
any replacement by a classical unit-vector profile. -/
theorem exact_bond (χ : α→ℂ) (H : ∀ i,conj (χ i)*χ i=1) (k : ℕ) {i j : α} (ij : i≠j)
    {q : ℂ} (nq : q≠0) (hχ : χ j=q*χ i) :
    localGram χ i j (k+1)=((Fintype.card α-2).choose k:ℂ)*(2-q-q⁻¹) := by
  have F (s : Finset α) : conj (amp χ s)*(amp χ s-amp χ (flip i j s))=
      (if i∈s∧j∉s then 1-q else 0)+(if j∈s∧i∉s then 1-q⁻¹ else 0) := by
    rw [swap_amplitude χ ij nq hχ]
    by_cases A : i∈s <;> by_cases B : j∈s <;>
      simp [A,B,mul_sub,←mul_assoc,unit_amp χ H,nq]
  simp only [localGram,F,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mismatch_count k ij,mismatch_count k ij.symm]
  ring

theorem gram_mass (χ : α→ℂ) (H : ∀ i,conj (χ i)*χ i=1) (k : ℕ) :
    (∑ s ∈ slice α k,conj (amp χ s)*amp χ s)=((Fintype.card α).choose k:ℂ) := by
  simp [unit_amp χ H,slice,Finset.card_powersetCard]

end AdS5CFT4.Perturbative.Texture
#print axioms AdS5CFT4.Perturbative.Texture.exact_bond
