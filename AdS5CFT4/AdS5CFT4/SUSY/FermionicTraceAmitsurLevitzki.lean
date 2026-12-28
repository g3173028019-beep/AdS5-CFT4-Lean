import AdS5CFT4.SUSY.FermionicTraceStandardWord
import AdS5CFT4.SUSY.FermionicTraceTopCoefficient
/-! Matrix-valued finite-color alternating relation of degree 2N,
derived from the already checked original exterior nilpotence
and actual order-sensitive matrix multiplication. -/
noncomputable section
namespace AdS5CFT4.SUSY.FermionicTracePolarization
open Matrix Finset
open scoped Classical BigOperators

def standardPoly {N m : ℕ} (X : Fin m→Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
    ∑ σ:Equiv.Perm (Fin m), (((Equiv.Perm.sign σ:ℤˣ):ℤ):ℂ) • ordered m X σ

lemma sum_inj_perm {m : ℕ} {A : Type*} [AddCommMonoid A] (g : (Fin m→Fin m)→A) :
    (∑ f∈(univ.filter Function.Injective),g f) = ∑ σ:Equiv.Perm (Fin m),g σ := by
  symm
  apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin m)) _=> (fun k:Fin m=>σ k))
  · intro σ _
    exact mem_filter.mpr ⟨mem_univ _,σ.injective⟩
  · intro σ _ τ _ E
    apply Equiv.ext
    intro k
    exact congrFun E k
  · intro f hf
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (mem_filter.mp hf).2)
    exact ⟨σ,mem_univ _,rfl⟩
  · intro σ _
    rfl

lemma read_entry {N m : ℕ} (X : Fin m→Matrix (Fin N) (Fin N) ℂ)
    (f : Fin m→Fin m) (i j : Fin N) :
    topCoeff m ((ExteriorAlgebra.ιMulti ℂ m (eVec m∘f) • liftM (I:=Fin m) (ordered m X f)) i j) =
      ordered m X f i j * topCoeff m (ExteriorAlgebra.ιMulti ℂ m (eVec m∘f)) := by
  simp only [Matrix.smul_apply,liftM,Matrix.map_apply,smul_eq_mul]
  rw [←Algebra.commutes (ordered m X f i j),←Algebra.smul_def,map_smul,smul_eq_mul]

theorem actual_Amitsur_Levitzki (N : ℕ) (X : Fin (2*N)→Matrix (Fin N) (Fin N) ℂ) :
    standardPoly X=0 := by
  have H := actual_loaded_nilpotent X
  rw [loaded_expansion] at H
  ext i j
  have E := congrArg (fun M : Matrix (Fin N) (Fin N) (E (Fin (2*N)))=>topCoeff (2*N) (M i j)) H
  simp only [Matrix.sum_apply,Matrix.zero_apply,map_sum,map_zero] at E
  let g := fun f : Fin (2*N)→Fin (2*N) =>
    ordered (2*N) X f i j * topCoeff (2*N) (ExteriorAlgebra.ιMulti ℂ (2*N) (eVec (2*N)∘f))
  have HE : ∑ f,g f=0 := by
    convert E using 1
    apply sum_congr rfl
    intro f _
    have VV : (fun a : Fin (2*N) => @Pi.single (Fin (2*N)) (fun _=>ℂ)
        (fun _=>inferInstance) (fun x y=>Classical.propDecidable (x=y)) (f a) 1) =
        eVec (2*N)∘f := by
      funext a k
      simp [eVec,Function.comp_def,Pi.single_apply]
    rw [VV]
    exact (read_entry X f i j).symm
  have HF : (∑ f,g f)=(∑ f∈univ.filter Function.Injective,g f) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro f _
    by_cases hf:Function.Injective f
    · simp [hf]
    · simp [hf,g,repeated_wedge _ _ hf]
  rw [HF,sum_inj_perm] at HE
  unfold standardPoly
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
  convert HE using 1
  apply sum_congr rfl
  intro σ _
  change _=ordered (2*N) X σ i j * topCoeff (2*N) (ExteriorAlgebra.ιMulti ℂ (2*N) (eVec (2*N)∘σ))
  rw [read_perm,mul_comm]

#print axioms actual_Amitsur_Levitzki
end AdS5CFT4.SUSY.FermionicTracePolarization
