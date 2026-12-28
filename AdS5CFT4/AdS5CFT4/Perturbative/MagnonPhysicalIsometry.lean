import AdS5CFT4.Perturbative.MagnonCyclicity
import AdS5CFT4.Perturbative.MagnonPhysicalLinearity

/-! Actual Hermitian unitarity of the one residual
psu(2|2) normalized scattering factor at its nonsingular
physical real momenta. Let preservation of every inner
product against a given vector define an invariant
submodule. The genuine highest vector lies in it, and the
independently derived cyclicity forces the entire actual
16-dimensional tensor space. No invented scalar dressing
constraint or arbitrary full two-copy YB assertion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex Finset
open scoped BigOperators ComplexConjugate

def gramDomain(g p q:ℝ):Submodule ℂ Tensor where
  carrier:={v | ∀w:Tensor,tensorHerm (normalizedPhysical g p q v) (normalizedPhysical g p q w)=tensorHerm v w}
  zero_mem':=by
    intro w
    have H:=physical_smul g p q 0 (0:Tensor)
    simp only [zero_smul] at H
    rw [H]
    simp [tensorHerm]
  add_mem':=by
    intro x y X Y
    change ∀w:Tensor,tensorHerm (normalizedPhysical g p q x) (normalizedPhysical g p q w)=tensorHerm x w at X
    change ∀w:Tensor,tensorHerm (normalizedPhysical g p q y) (normalizedPhysical g p q w)=tensorHerm y w at Y
    intro w
    rw [physical_add,tensorHerm_add,tensorHerm_add,X w,Y w]
  smul_mem':=by
    intro c x X
    change ∀w:Tensor,tensorHerm (normalizedPhysical g p q x) (normalizedPhysical g p q w)=tensorHerm x w at X
    intro w
    rw [physical_smul,tensorHerm_smul,tensorHerm_smul,X w]

theorem gram_domain_top(g p q:ℝ)(N:normPhysical g p q≠0):ket (bos false) (bos false)∈gramDomain g p q:=by
  intro w
  rw [actual_top_vector g p q N,herm_top_left,herm_top_left,top_row g p q N]

theorem gram_domain_Q(g p q:ℝ)(i j:Bool)(v:Tensor)(H:v∈gramDomain g p q):
    qPhys g p q i j v∈gramDomain g p q:=by
  change ∀w:Tensor,tensorHerm (normalizedPhysical g p q v) (normalizedPhysical g p q w)=tensorHerm v w at H
  intro w
  calc _=tensorHerm (qPhys g q p i j (normalizedPhysical g p q v)) (normalizedPhysical g p q w):=by rw [physical_intertwinesQ]
       _=tensorHerm (normalizedPhysical g p q v) (sPhys g q p j i (normalizedPhysical g p q w)):=physical_hermitian_adjoint _ _ _ _ _ _ _
       _=tensorHerm (normalizedPhysical g p q v) (normalizedPhysical g p q (sPhys g p q j i w)):=by rw [physical_intertwinesS]
       _=tensorHerm v (sPhys g p q j i w):=H _
       _=_:=(physical_hermitian_adjoint _ _ _ _ _ _ _).symm

theorem gram_domain_S(g p q:ℝ)(i j:Bool)(v:Tensor)(H:v∈gramDomain g p q):
    sPhys g p q j i v∈gramDomain g p q:=by
  change ∀w:Tensor,tensorHerm (normalizedPhysical g p q v) (normalizedPhysical g p q w)=tensorHerm v w at H
  intro w
  calc _=tensorHerm (sPhys g q p j i (normalizedPhysical g p q v)) (normalizedPhysical g p q w):=by rw [physical_intertwinesS]
       _=tensorHerm (normalizedPhysical g p q v) (qPhys g q p i j (normalizedPhysical g p q w)):=physical_hermitian_adjoint_rev _ _ _ _ _ _ _
       _=tensorHerm (normalizedPhysical g p q v) (normalizedPhysical g p q (qPhys g p q i j w)):=by rw [physical_intertwinesQ]
       _=tensorHerm v (qPhys g p q i j w):=H _
       _=_:=(physical_hermitian_adjoint_rev _ _ _ _ _ _ _).symm

theorem dNZ(g p:ℝ):Dp g p≠0:=by
  intro H
  have J:=congrArg conj H
  exact aNZ g p (by simpa [Dp] using J)

theorem physical_cyclic_T(g p q:ℝ)(N:normPhysical g p q≠0):
    Ap g p*(Up p)⁻¹*Cp g q-Up p*Ap g q*Cp g p≠0:=by
  have T0:T (Up p) (cp g p) (cp g q)≠0:=by
    intro H
    apply N
    unfold normPhysical normFactor
    rw [H]
    ring
  have E:Ap g p*(Up p)⁻¹*Cp g q-Up p*Ap g q*Cp g p=
      -(Up p)⁻¹*Ap g p*Ap g q*T (Up p) (cp g p) (cp g q):=by
    unfold T cp
    field_simp [aNZ g p,aNZ g q,uNZ p]
    <;>ring
  rw [E]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (uNZ p))) (aNZ g p)) (aNZ g q)) T0

theorem physical_cyclic_W(g p q:ℝ)(N:normPhysical g q p≠0):
    (Up p)^2*Ap g q*Dp g p-Bp g p*Cp g q≠0:=by
  have W0:W g (Up p) (cp g q) (cp g p)≠0:=by
    intro H
    apply N
    unfold normPhysical normFactor
    rw [H]
    ring
  have E:(Up p)^2*Ap g q*Dp g p-Bp g p*Cp g q=
      (Ap g q/Ap g p)*W g (Up p) (cp g q) (cp g p):=by
    unfold W
    rw [←(phys_params g p).2.1,←(phys_params g p).1]
    unfold cp
    field_simp [aNZ g p,aNZ g q]
    <;>ring
  rw [E]
  exact mul_ne_zero (div_ne_zero (aNZ g q) (aNZ g p)) W0

theorem actual_hermitian_isometry(g p q:ℝ)(N:normPhysical g p q≠0)(R:normPhysical g q p≠0)(v w:Tensor):
    tensorHerm (normalizedPhysical g p q v) (normalizedPhysical g p q w)=tensorHerm v w:=by
  have H:=literal_cyclic (gramDomain g p q) (Ap g p) (Bp g p) (Cp g p) (Dp g p)
    (Ap g q) (Bp g q) (Cp g q) (Dp g q) (Up p)
    (aNZ _ _) (aNZ _ _) (dNZ _ _) (dNZ _ _) (uNZ _) (physical_cyclic_T _ _ _ N)
    (physical_cyclic_W _ _ _ R) (gram_domain_top _ _ _ N)
    (fun i j x J=>gram_domain_Q g p q i j x J)
    (fun j i x J=>gram_domain_S g p q i j x J) v
  exact H w

theorem actual_hermitian_unitary(g p q:ℝ)(N:normPhysical g p q≠0)(R:normPhysical g q p≠0):
    (∀v w:Tensor,tensorHerm (normalizedPhysical g p q v) w=tensorHerm v (normalizedPhysical g q p w)):=by
  intro v w
  have E:=actual_hermitian_isometry g p q N R v (normalizedPhysical g q p w)
  rw [actual_physical_reverse g q p R N] at E
  exact E

#print axioms actual_hermitian_isometry
#print axioms actual_hermitian_unitary
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
