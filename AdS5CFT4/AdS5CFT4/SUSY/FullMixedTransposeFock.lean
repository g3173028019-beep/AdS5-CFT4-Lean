import AdS5CFT4.SUSY.FullMixedModes
import AdS5CFT4.SUSY.HarmonicPairExteriorRotation
/-! Actual color-index transpose involution on arbitrary finite
mixed Fock. Reversal acts on even occupations and on the genuine
Grassmann algebra, not a commuting surrogate. The normalized
fermionic jet weight is unchanged by color transpose. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical

def ct {K N : ℕ} : Color K N ≃ Color K N :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

@[simp] lemma ct_read {K N : ℕ} (a : Fin K) (i j : Fin N) : ct (a,i,j)=(a,j,i) := rfl
@[simp] lemma ct_sq {K N : ℕ} (p : Color K N) : ct (ct p)=p := by rcases p with ⟨a,i,j⟩;rfl

def ctOcc {K N : ℕ} (t : Occ K N) : Occ K N := Finsupp.domCongr ct t
@[simp] lemma ctOcc_read {K N : ℕ} (t : Occ K N) (p : Color K N) :
    ctOcc t p=t (ct p) := by
  rw [ctOcc,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  rcases p with ⟨a,i,j⟩;rfl

lemma ct_up {K N : ℕ} (p : Color K N) (t : Occ K N) :
    ctOcc (up p t)=up (ct p) (ctOcc t) := by
  ext q
  simp only [ctOcc_read,up_read]
  have H : p=ct q ↔ ct p=q := by
    constructor <;> intro E
    · rw [E,ct_sq]
    · rw [←E,ct_sq]
  simp [H]

lemma ct_dn {K N : ℕ} (p : Color K N) (t : Occ K N) :
    ctOcc (dn p t)=dn (ct p) (ctOcc t) := by
  ext q
  simp only [ctOcc_read,dn_read]
  have H : p=ct q ↔ ct p=q := by
    constructor <;> intro E
    · rw [E,ct_sq]
    · rw [←E,ct_sq]
  simp [H]

def ctVec {K N : ℕ} : DerivativeFermion.Vec K N→ₗ[ℂ] DerivativeFermion.Vec K N where
  toFun v p:=v (ct p)
  map_add' a b:=rfl
  map_smul' a v:=rfl

def ctFer {K N : ℕ} : F K N→ₐ[ℂ] F K N := ExteriorAlgebra.map ctVec

lemma ct_basis {K N : ℕ} (p : Odd K N) :
    ctVec (DerivativeFermion.basis p)=DerivativeFermion.basis (ct p) := by
  funext q
  change (DerivativeFermion.basis p) (ct q) = DerivativeFermion.basis (ct p) q
  simp only [DerivativeFermion.basis,Pi.single_apply]
  have H : ct q=p ↔ q=ct p := by
    constructor <;> intro E
    · rw [←E,ct_sq]
    · rw [E,ct_sq]
  simp [H]

lemma ct_create_raw {K N : ℕ} (p : Odd K N) (v : F K N) :
    ctFer (DerivativeFermion.C p v)=DerivativeFermion.C (ct p) (ctFer v) := by
  change ctFer (DerivativeFermion.χ p*v)=DerivativeFermion.χ (ct p)*ctFer v
  rw [map_mul,ctFer,DerivativeFermion.χ,ExteriorAlgebra.map_apply_ι,ct_basis]
  rfl

lemma ct_remove_raw {K N : ℕ} (p : Odd K N) (v : F K N) :
    ctFer (DerivativeFermion.A p v)=DerivativeFermion.A (ct p) (ctFer v) := by
  have H : (LinearMap.proj (R:=ℂ) (φ:=fun _ : Odd K N=>ℂ) (ct p)).comp ctVec =
    LinearMap.proj p := by apply LinearMap.ext; intro q; change q (ct (ct p))=q p; rw [ct_sq]
  unfold ctFer DerivativeFermion.A
  rw [HarmonicPair.actual_contract_natural,H]

def colorTranspose {K L N : ℕ} : Op K L N :=
  Finsupp.lsum ℂ (fun t=>(Finsupp.lsingle (ctOcc t)).comp ctFer.toLinearMap)

lemma ct_single {K L N : ℕ} (t : Occ K N) (v : F L N) :
    colorTranspose (Finsupp.single t v)=Finsupp.single (ctOcc t) (ctFer v) := by
  rw [colorTranspose,Finsupp.lsum_single]
  rfl

theorem ct_BC {K L N : ℕ} (p : Color K N) :
    colorTranspose*BC (L:=L) p=BC (ct p)*colorTranspose := by
  apply Finsupp.lhom_ext
  intro t v
  simp only [Module.End.mul_apply,BC_single,ct_single,ct_up]

theorem ct_BA {K L N : ℕ} (p : Color K N) :
    colorTranspose*BA (L:=L) p=BA (ct p)*colorTranspose := by
  apply Finsupp.lhom_ext
  intro t v
  simp only [Module.End.mul_apply,BA_single,ct_single,map_smul,ct_dn,ctOcc_read,ct_sq]

theorem ct_FCraw {K L N : ℕ} (p : Odd L N) :
    colorTranspose*FCraw (B:=K) p=FCraw (ct p)*colorTranspose := by
  apply Finsupp.lhom_ext
  intro t v
  simp only [Module.End.mul_apply,FCraw_single,ct_single,ct_create_raw]

theorem ct_FAraw {K L N : ℕ} (p : Odd L N) :
    colorTranspose*FAraw (B:=K) p=FAraw (ct p)*colorTranspose := by
  apply Finsupp.lhom_ext
  intro t v
  simp only [Module.End.mul_apply,FAraw_single,ct_single,ct_remove_raw]

#print axioms ct_BC
#print axioms ct_BA
#print axioms ct_FCraw
#print axioms ct_FAraw
end AdS5CFT4.SUSY.FullMixed
