import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! Actual minimal-rank cyclic eigenbasis for a rational beta F-flat
pair. The endomorphisms act on the actual color column-vector space.
At dimension n, a primitive q of order n generates n distinct
eigenvalues from any nonzero eigenvector. Unlike an explicit clock
ansatz, this proves the basis for every invertible pair at that rank. -/
open Module LinearMap Function
noncomputable section
namespace AdS5CFT4.Localization.BetaOrbit
abbrev V(n:ℕ):=Fin n→ℂ
abbrev E(n:ℕ):=Module.End ℂ (V n)
def orbit{n:ℕ}(Y:E n)(v:V n)(j:ℕ):V n:=(Y^j) v
lemma orbit_zero{n:ℕ}(Y:E n)(v:V n):orbit Y v 0=v:=by simp [orbit]
lemma orbit_succ{n:ℕ}(Y:E n)(v:V n)(j:ℕ):
    orbit Y v (j+1)=Y (orbit Y v j):=by rw [orbit,pow_succ',Module.End.mul_apply];rfl
lemma orbit_nonzero{n:ℕ}(Y:E n)(YI:Injective Y){v:V n}(V0:v≠0)(j:ℕ):
    orbit Y v j≠0:=by
  induction j with
  | zero=>simpa [orbit_zero] using V0
  | succ j ih=>
    rw [orbit_succ]
    intro H
    apply ih
    exact YI (H.trans (map_zero Y).symm)
lemma relation_apply{n:ℕ}{X Y:E n}{q:ℂ}(H:X*Y=q •(Y*X))(v:V n):
    X (Y v)=q • Y (X v):=by
  exact congrArg (fun A:E n↦A v) H
lemma orbit_eigen{n:ℕ}{X Y:E n}{q l:ℂ}(H:X*Y=q •(Y*X)){v:V n}
    (HV:X v=l • v)(j:ℕ):X (orbit Y v j)=(l*q^j) • orbit Y v j:=by
  induction j with
  | zero=>simpa [orbit_zero] using HV
  | succ j ih=>
    rw [orbit_succ,relation_apply H,ih,map_smul,smul_smul,pow_succ]
    rw [show q*(l*q^j)=l*(q^j*q) by ring]
lemma eigenvalue_nonzero{n:ℕ}{X:E n}(XI:Injective X){l:ℂ}{v:V n}
    (V0:v≠0)(HV:X v=l • v):l≠0:=by
  intro L
  apply V0
  apply XI
  rw [map_zero,HV,L,zero_smul]
/-- The family is independent without assuming that n is the rank. -/
theorem orbit_independent{d n:ℕ}{X Y:E d}{q l:ℂ}
    (Q:IsPrimitiveRoot q n)(H:X*Y=q •(Y*X))(YI:Injective Y)
    {v:V d}(V0:v≠0)(L0:l≠0)(HV:X v=l • v):
    LinearIndependent ℂ (fun i:Fin n↦orbit Y v i.val):=by
  apply Module.End.eigenvectors_linearIndependent' X (fun i:Fin n↦l*q^i.val)
  · intro i j E
    exact Fin.ext (Q.pow_inj i.isLt j.isLt (mul_left_cancel₀ L0 E))
  · intro i
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
    exact ⟨orbit_eigen H HV _,orbit_nonzero Y YI V0 _⟩
/-- For arbitrary invertible pair at primitive order equal to color
rank, there is a genuine cyclic eigenbasis (not assumed diagonal). -/
theorem exists_cyclic_basis(n:ℕ)(X Y:E (n+1)){q:ℂ}
    (Q:IsPrimitiveRoot q (n+1))(H:X*Y=q •(Y*X))(XI:Injective X)(YI:Injective Y):
    ∃ l:ℂ,∃ v:V (n+1),∃ B:Basis (Fin (n+1)) ℂ (V (n+1)),
      l≠0 ∧ v≠0 ∧ X v=l • v ∧
      (∀i,B i=orbit Y v i.val) ∧ (∀i,X (B i)=(l*q^i.val) • B i):=by
  obtain ⟨l,L⟩:=X.exists_eigenvalue
  obtain ⟨v,HV⟩:=L.exists_hasEigenvector
  have V0:v≠0:=HV.2
  have Xv:=HV.apply_eq_smul
  have L0:=eigenvalue_nonzero XI V0 Xv
  have I:=orbit_independent Q H YI V0 L0 Xv
  let B:=basisOfLinearIndependentOfCardEqFinrank' (fun i:Fin (n+1)↦orbit Y v i.val) I (by simp [V,Module.finrank_pi])
  refine ⟨l,v,B,L0,V0,Xv,?_,?_⟩
  · intro i
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ I _) i
  · intro i
    change X (B i)=(l*q^i.val) • B i
    have J:B i=orbit Y v i.val:=congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ I _) i
    rw [J]
    exact orbit_eigen H Xv _
#print axioms orbit_independent
#print axioms exists_cyclic_basis
end AdS5CFT4.Localization.BetaOrbit
