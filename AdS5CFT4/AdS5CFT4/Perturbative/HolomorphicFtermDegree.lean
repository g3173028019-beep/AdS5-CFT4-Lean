import AdS5CFT4.Perturbative.HolomorphicFtermIdeal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! # All polynomial degrees: existence of the exact harmonic representative

Every homogeneous finite-color polynomial layer is finite-dimensional.
The normal-ordered Hamiltonian preserves degree. Its range is inside
the literal F-term ideal and intersects its kernel trivially by the
positive Gaussian theorem. Rank-nullity then supplies an actual
kernel representative modulo the F-term ideal in every charge layer,
without postulating a quotient eigenbasis or assuming the ideal radical.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.HolomorphicFterm
open MvPolynomial Finset
open Module
variable {F ι : Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]

theorem gen_hom (e : Gen F ι) : (gen e).IsHomogeneous 2 := by
  unfold gen
  apply IsHomogeneous.sum
  intro k _
  exact ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

theorem low_hom {n : ℕ} (p : Poly F ι) (hp : p.IsHomogeneous n) (e : Gen F ι) :
    (low e p).IsHomogeneous (n-2) := by
  unfold low
  apply IsHomogeneous.sum
  intro k _
  have A := ((hp.pderiv (i:=(e.1.val.1,e.2.1,k))).pderiv (i:=(e.1.val.2,k,e.2.2)))
  have B := ((hp.pderiv (i:=(e.1.val.2,e.2.1,k))).pderiv (i:=(e.1.val.1,k,e.2.2)))
  simpa only [Nat.sub_sub] using A.sub B

theorem derivative_const {p : Poly F ι} (hp : p.IsHomogeneous 0) (i : Coord F ι) :
    pderiv i p=0 := by
  rw [←totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at hp
  rw [hp,pderiv_C]

theorem low_small {n : ℕ} (hn : n<2) (p : Poly F ι) (hp : p.IsHomogeneous n) (e : Gen F ι) :
    low e p=0 := by
  unfold low
  apply Finset.sum_eq_zero
  intro k _
  have A := hp.pderiv (i:=(e.1.val.1,e.2.1,k))
  have B := hp.pderiv (i:=(e.1.val.2,e.2.1,k))
  have E : n-1=0 := by omega
  rw [E] at A B
  rw [derivative_const A,derivative_const B,sub_self]

theorem H_hom {n : ℕ} (p : Poly F ι) (hp : p.IsHomogeneous n) : (H p).IsHomogeneous n := by
  by_cases h : n<2
  · simp only [H,low_small h p hp,mul_zero,Finset.sum_const_zero]
    exact isHomogeneous_zero _ _ _
  · unfold H
    apply IsHomogeneous.sum
    intro e _
    have H := (gen_hom e).mul (low_hom p hp e)
    rwa [show 2+(n-2)=n by omega] at H

abbrev Layer (F ι : Type*) (n : ℕ) := homogeneousSubmodule (Coord F ι) ℂ n

local instance (n : ℕ) : FiniteDimensional ℂ (Layer F ι n) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

def Hn (n : ℕ) : Layer F ι n →ₗ[ℂ] Layer F ι n :=
  (Hmap.comp (homogeneousSubmodule (Coord F ι) ℂ n).subtype).codRestrict
    (homogeneousSubmodule (Coord F ι) ℂ n) (fun p=>H_hom p.val p.property)

@[simp] theorem Hn_val (n : ℕ) (p : Layer F ι n) : (Hn n p).val=H p.val := rfl

theorem layer_disjoint (n : ℕ) : Disjoint (LinearMap.ker (Hn (F:=F) (ι:=ι) n))
    (LinearMap.range (Hn n)) := by
  rw [Submodule.disjoint_def]
  intro p hp hq
  have L : H p.val=0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
  obtain ⟨q,hq⟩:=LinearMap.mem_range.mp hq
  have E : H q.val=p.val := congrArg Subtype.val hq
  apply Subtype.ext
  exact kernel_ideal_zero _ L (by rw [←E];exact H_mem_ideal q.val)

theorem layer_decomposition (n : ℕ) (p : Layer F ι n) :
    ∃ a b : Layer F ι n, H a.val=0 ∧ (b.val : Poly F ι)∈Fideal ∧ a+b=p := by
  let A := Hn (F:=F) (ι:=ι) n
  have d : finrank ℂ (Layer F ι n)≤finrank ℂ (LinearMap.ker A)+finrank ℂ (LinearMap.range A) := by
    rw [add_comm,LinearMap.finrank_range_add_finrank_ker]
  have h : LinearMap.ker A ⊔ LinearMap.range A=⊤ :=
    Submodule.eq_top_of_disjoint _ _ d (layer_disjoint n)
  have hp : p ∈ LinearMap.ker A ⊔ LinearMap.range A := h.symm ▸ Submodule.mem_top
  obtain ⟨a,ha,b,hb,e⟩:=Submodule.mem_sup.mp hp
  obtain ⟨c,hc⟩:=LinearMap.mem_range.mp hb
  have AC : H a.val=0 := congrArg Subtype.val (LinearMap.mem_ker.mp ha)
  have BC : H c.val=b.val := congrArg Subtype.val hc
  exact ⟨a,b,AC,by rw [←BC];exact H_mem_ideal c.val,e⟩

theorem homogeneous_representative {n : ℕ} (p : Poly F ι) (hp : p.IsHomogeneous n) :
    ∃ q : Poly F ι, q.IsHomogeneous n ∧ H q=0 ∧ p-q∈Fideal := by
  obtain ⟨a,b,ha,hb,e⟩:=layer_decomposition n ⟨p,hp⟩
  refine ⟨a.val,a.property,ha,?_⟩
  have E : a.val+b.val=p := congrArg Subtype.val e
  rw [←E,add_sub_cancel_left]
  exact hb

#print axioms H_hom
#print axioms layer_decomposition
#print axioms homogeneous_representative
end AdS5CFT4.Perturbative.HolomorphicFterm
