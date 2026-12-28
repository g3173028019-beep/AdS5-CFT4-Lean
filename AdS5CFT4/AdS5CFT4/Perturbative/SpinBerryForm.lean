import AdS5CFT4.Perturbative.SpinLongWave
import AdS5CFT4.Perturbative.HopfSpinString

/-! # Berry one-form of the actual polarized tensor product

Differentiate the measured many-spin overlap with the bra fixed at the
instant of measurement. The coherent-state phase is i⟨ψ|dψ⟩, so its real
part equals minus the Hopf connection in ket coordinates. In the complex
conjugate polarization it is plus the Hopf connection; this choice preserves
the exchange energy. -/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Complex Filter Finset Set
open scoped ComplexConjugate Topology BigOperators
set_option linter.unusedSimpArgs false
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem derivative_overlap (u : ℝ→α→Spinor) (v : α→Spinor) (t : ℝ)
    (unit : ∀ i,mag (u t i)=1) (D : ∀ i b,HasDerivAt (fun s=>u s i b) (v i b) t) :
    HasDerivAt (fun s=>productGram (u t) (u s)) (∑ i,sip (u t i) (v i)) t := by
  have each (i : α) : HasDerivAt (fun s=>sip (u t i) (u s i)) (sip (u t i) (v i)) t := by
    simp only [sip,Fintype.sum_bool]
    exact ((D _ true).const_mul _).add ((D _ false).const_mul _)
  have H:= HasDerivAt.fun_finsetProd (u:=univ) (fun i _=>each i)
  simp only [measured_gram]
  simpa [sip_self,unit] using H

def reflected (u : Spinor) : Spinor := fun b=>conj (u b)
theorem reflected_sip (u v : Spinor) : sip (reflected u) (reflected v)=conj (sip u v) := by
  simp [sip,reflected, mul_comm]
theorem reflected_mass (u : Spinor) : mag (reflected u)=mag u := by simp [mag,reflected]
theorem reflected_bond (u : α→Spinor) (unit : ∀ i,mag (u i)=1) {i j : α} (ij : i≠j) :
    bondElement (reflected ∘ u) i j=bondElement u i j := by
  simp only [bondElement,swapped_amp,mul_sub,Finset.sum_sub_distrib]
  change productGram (reflected ∘ u) (reflected ∘ u)-productGram (reflected ∘ u) ((reflected ∘ u) ∘Equiv.swap i j)=
    productGram u u-productGram u (u ∘Equiv.swap i j)
  have r (p:α) : mag ((reflected ∘ u) p)=1 := (reflected_mass _).trans (unit p)
  rw [unit_product _ r,unit_product _ unit,pair_only _ r ij,pair_only _ unit ij]
  simp [reflected_sip,Function.comp_def]
theorem reflected_kinetic (u v : α→Spinor) :
    (I*(∑ i,sip (reflected (u i)) (reflected (v i)))).re=∑ i,(sip (u i) (v i)).im := by
  simp [reflected_sip,Complex.mul_re]

/-- Unshifted spatial lattice average of the measured time Berry form. -/
theorem berry_continuum (u v : ℝ→Spinor) (C : Continuous (fun x=>(sip (u x) (v x)).im)) :
    Tendsto (fun n : ℕ=>dx n*(I*∑ i : Fin (n+1),sip (reflected (u (site n i.val)))
      (reflected (v (site n i.val)))).re) atTop (𝓝 (∫ x in 0..1,(sip (u x) (v x)).im)) := by
  let b:=fun x=>(sip (u x) (v x)).im
  have h:=tagged_sum b C site (fun n j _=>⟨le_rfl,by linarith [step_size n j,dx_pos n]⟩)
  apply h.congr
  intro n
  have B:=reflected_kinetic (fun i : Fin (n+1)=>u (site n i.val)) (fun i=>v (site n i.val))
  rw [B,←Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i=>b (site n i)) (n+1)]

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.derivative_overlap
#print axioms AdS5CFT4.Perturbative.LongWave.berry_continuum
