import AdS5CFT4.Perturbative.TextureBond

/-! # Exact coherent-state exchange of the physical SU(2) chain

On an arbitrary tensor product of normalized spinors the full many-spin
inner product of 1−P on a single bond is a quarter of the squared chord
of its two Bloch-sphere points. No assumption of equal occupations or
special phases is needed; arbitrary product states need not be cyclic.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Complex Finset
open scoped BigOperators ComplexConjugate
set_option linter.unusedSimpArgs false

abbrev Spinor := Bool→ℂ
def mag (u : Spinor) : ℝ := normSq (u false)+normSq (u true)
def sip (u v : Spinor) : ℂ := ∑ b : Bool, conj (u b)*v b
def bloch (u : Spinor) : Fin 3→ℝ :=
  ![2*(conj (u false)*u true).re,2*(conj (u false)*u true).im,normSq (u false)-normSq (u true)]

theorem sip_self (u : Spinor) : sip u u=(mag u:ℂ) := by
  apply Complex.ext <;> simp [sip,mag,Fintype.sum_bool,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring
theorem sip_swap (u v : Spinor) : sip v u=conj (sip u v) := by simp [sip,map_sum,map_mul,mul_comm]
theorem sip_pair (u v : Spinor) : sip u v*sip v u=(normSq (sip u v):ℂ) := by
  rw [sip_swap u v];exact Complex.mul_conj _
theorem bloch_chord (u v : Spinor) :
    (∑ q : Fin 3,(bloch u q-bloch v q)^2)=(mag u+mag v)^2-4*normSq (sip u v) := by
  simp [bloch,mag,sip,Fin.sum_univ_three,Fintype.sum_bool,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

variable {α : Type*} [Fintype α] [DecidableEq α]
def productAmp (u : α→Spinor) (s : α→Bool) : ℂ := ∏ j,u j (s j)
def productGram (u v : α→Spinor) : ℂ := ∑ s : α→Bool,conj (productAmp u s)*productAmp v s

theorem measured_gram (u v : α→Spinor) : productGram u v=∏ j,sip (u j) (v j) := by
  simp only [productGram,productAmp,map_prod,←Finset.prod_mul_distrib,sip,Fintype.prod_sum]
theorem unit_product (u : α→Spinor) (hu : ∀ j,mag (u j)=1) : productGram u u=1 := by simp [measured_gram,sip_self,hu]

theorem swapped_amp (u : α→Spinor) (i j : α) (s : α→Bool) :
    productAmp u (s ∘ Equiv.swap i j) = productAmp (u ∘ Equiv.swap i j) s := by
  unfold productAmp
  simpa [Function.comp_def] using
    Equiv.prod_comp (Equiv.swap i j) (fun k=>u (Equiv.swap i j k) (s k))

theorem pair_only (u : α→Spinor) (hu : ∀ j,mag (u j)=1) {i j : α} (h : i≠j) :
    productGram u (u ∘ Equiv.swap i j)=((normSq (sip (u i) (u j))):ℂ) := by
  rw [measured_gram]
  let g:=fun k=>sip (u k) (u (Equiv.swap i j k))
  change ∏ k,g k=_
  rw [←Finset.mul_prod_erase univ g (mem_univ i)]
  rw [←Finset.mul_prod_erase (univ.erase i) g (show j∈univ.erase i by simp [h.symm])]
  have tail : ∏ k∈(univ.erase i).erase j,g k=1 := by
    apply Finset.prod_eq_one; intro k hk
    obtain ⟨kj,ht⟩:=Finset.mem_erase.mp hk
    obtain ⟨ki,_⟩:=Finset.mem_erase.mp ht
    simp [g,Equiv.swap_apply_of_ne_of_ne ki kj,sip_self,hu]
  simp [tail,g,sip_pair]

def bondElement (u : α→Spinor) (i j : α) : ℂ :=
  ∑ s : α→Bool,conj (productAmp u s)*(productAmp u s-productAmp u (s ∘ Equiv.swap i j))

theorem exact_bloch_bond (u : α→Spinor) (hu : ∀ j,mag (u j)=1) {i j : α} (h : i≠j) :
    bondElement u i j=(((∑ q : Fin 3,(bloch (u i) q-bloch (u j) q)^2)/4:ℝ):ℂ) := by
  simp only [bondElement,swapped_amp,mul_sub,Finset.sum_sub_distrib]
  change productGram u u-productGram u (u ∘ Equiv.swap i j)=_
  rw [unit_product u hu,pair_only u hu h,bloch_chord,hu,hu]
  push_cast;ring

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.exact_bloch_bond
