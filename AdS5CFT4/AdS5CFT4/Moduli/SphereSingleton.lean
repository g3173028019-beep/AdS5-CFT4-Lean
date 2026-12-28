import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Free 4d on-shell letter shells in spinor variables. Translation is
multiplication by the *actual* null momentum p_{a dot b}=λ_a ̃λ_b,
not four independent derivative oscillators. Degree n descendants of
helicity seeds are proved to span exactly the entire bidegree space.
The free state-operator map to S³ cylinder energies Δ+n is a physical
input; there is no interacting short-spectrum assertion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace AdS5CFT4.Moduli.Letters
open MvPolynomial Module Submodule
open scoped BigOperators

abbrev Ax := Fin 2 ⊕ Fin 2
abbrev Poly := MvPolynomial Ax ℂ
def leftSpin (i : Fin 2) : Poly := X (Sum.inl i)
def rightSpin (i : Fin 2) : Poly := X (Sum.inr i)
def momentum (i j : Fin 2) := leftSpin i*rightSpin j

theorem massless_and_transverse (i : Fin 2) :
    momentum 0 0*momentum 1 1-momentum 0 1*momentum 1 0=0 ∧
    momentum 0 i*leftSpin 1-momentum 1 i*leftSpin 0=0 ∧
    momentum i 0*rightSpin 1-momentum i 1*rightSpin 0=0 := by
  unfold momentum
  exact ⟨by ring,by ring,by ring⟩

abbrev Bi (p q : ℕ) := Fin (p+1) × Fin (q+1)
def powers (p q : ℕ) (a : Bi p q) : Ax→₀ℕ := Finsupp.equivFunOnFinite.symm fun
  | .inl i=>if i=0 then a.1.val else p-a.1.val
  | .inr i=>if i=0 then a.2.val else q-a.2.val

def mon (p q : ℕ) (i : Bi p q) : Poly := monomial (powers p q i) 1
def shell (p q : ℕ) := Submodule.span ℂ (Set.range (mon p q))

theorem actual_helicity_dimension (p q : ℕ) : finrank ℂ (shell p q)=(p+1)*(q+1) := by
  have inj : Function.Injective (powers p q) := by
    intro a b h
    have h1 := DFunLike.congr_fun h (Sum.inl 0)
    have h2 := DFunLike.congr_fun h (Sum.inr 0)
    simp [powers] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have li : LinearIndependent ℂ (mon p q) :=
    (basisMonomials Ax ℂ).linearIndependent.comp _ inj
  calc
    _ = Fintype.card (Bi p q) := finrank_span_eq_card li
    _ = _ := by simp [Bi]

def insert {p : ℕ} (i : Fin 2) (d : Fin (p+1)) : Fin (p+2) :=
  if i=0 then d.succ else d.castSucc

theorem product_translation {p q : ℕ} (i j : Fin 2) (s : Bi p q) :
    momentum i j*mon p q s = mon (p+1) (q+1) (insert i s.1,insert j s.2) := by
  unfold mon momentum leftSpin rightSpin X
  rw [monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul]
  apply congrArg (fun e : Ax→₀ℕ ↦ (monomial e (1:ℂ):Poly))
  apply Finsupp.ext
  intro a
  cases a with
  | inl k =>
    fin_cases i <;> fin_cases k <;> simp [powers,insert,Finsupp.single_apply] <;> omega
  | inr k =>
    fin_cases j <;> fin_cases k <;> simp [powers,insert,Finsupp.single_apply] <;> omega

private theorem peel {p : ℕ} (a : Fin (p+2)) : ∃ (i : Fin 2) (b : Fin (p+1)),insert i b=a := by
  refine Fin.cases ?_ (fun b ↦ ?_) a
  · exact ⟨1,0,rfl⟩
  · exact ⟨0,b,rfl⟩

def allTranslates (V : Submodule ℂ Poly) := Submodule.span ℂ
  {f : Poly | ∃ (i j : Fin 2) (g : Poly),g∈V ∧ f=momentum i j*g}

/-- In particular the derivative count automatically quotients all
on-shell trace and Weyl/Maxwell equation redundancies present in
spinor-helicity wave functions. -/
theorem translates_exact (p q : ℕ) : allTranslates (shell p q)=shell (p+1) (q+1) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨i,j,g,hg,rfl⟩
    induction hg using Submodule.span_induction with
    | mem g h =>
      rcases h with ⟨s,rfl⟩
      rw [product_translation]
      exact Submodule.subset_span ⟨_,rfl⟩
    | zero => simp
    | add g h _ _ a b => rw [mul_add]; exact add_mem a b
    | smul z g _ a => rw [mul_smul_comm]; exact smul_mem _ _ a
  · apply Submodule.span_le.mpr
    rintro f ⟨⟨a,b⟩,rfl⟩
    obtain ⟨i,d,rfl⟩ := peel a
    obtain ⟨j,e,rfl⟩ := peel b
    exact Submodule.subset_span ⟨i,j,mon p q (d,e),Submodule.subset_span ⟨(d,e),rfl⟩,
      (product_translation i j (d,e)).symm⟩

def descend (s t : ℕ) : ℕ→Submodule ℂ Poly
  | 0=>shell s t | n+1=>allTranslates (descend s t n)

theorem descendants (s t n : ℕ) : descend s t n=shell (s+n) (t+n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [descend,ih,translates_exact]; rfl

theorem free_shells (n : ℕ) :
    finrank ℂ (descend 0 0 n)=(n+1)^2 ∧
    finrank ℂ (descend 1 0 n)+finrank ℂ (descend 0 1 n)=2*(n+1)*(n+2) ∧
    finrank ℂ (descend 2 0 n)+finrank ℂ (descend 0 2 n)=2*(n+1)*(n+3) := by
  have dim (s t : ℕ) : finrank ℂ (descend s t n)=(s+n+1)*(t+n+1) := by
    have h := descendants s t n
    exact (congrArg (fun V : Submodule ℂ Poly ↦ finrank ℂ V) h).trans (actual_helicity_dimension _ _)
  rw [dim,dim,dim,dim,dim]
  exact ⟨by ring,by ring,by ring⟩

#print axioms translates_exact
#print axioms free_shells
end AdS5CFT4.Moduli.Letters
