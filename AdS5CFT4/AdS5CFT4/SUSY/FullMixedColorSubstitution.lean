import AdS5CFT4.SUSY.FullMixedFockTensor
/-! An actual graded color-linear substitution on the whole
polynomial/exterior state space: arbitrary matrix image for
every color unit, retaining the literal even/odd label and
normalized odd-mode scale. In particular, this admits the
SU traceless projection and noninjective color coalescence. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open scoped TensorProduct BigOperators
open SL2Finite (Ix Mat E PE)
def evenImage {K N M:ℕ}(f:Ix N→Mat M ℂ)(p:Color K N):EPoly K M:=
  ∑r:Ix M,(f p.2 r.1 r.2) • MvPolynomial.X (p.1,r)
def evenMap {K N M:ℕ}(f:Ix N→Mat M ℂ):EPoly K N→ₐ[ℂ]EPoly K M:=
  MvPolynomial.aeval (evenImage f)
def oddLinear {L N M:ℕ}(f:Ix N→Mat M ℂ):
    DerivativeFermion.Vec L N→ₗ[ℂ]DerivativeFermion.Vec L M:=
  (Pi.basisFun ℂ (Odd L N)).constr ℂ
    (fun p=>∑r:Ix M,(f p.2 r.1 r.2) • DerivativeFermion.basis (p.1,r))
def oddMap {L N M:ℕ}(f:Ix N→Mat M ℂ):F L N→ₐ[ℂ]F L M:=
  ExteriorAlgebra.map (oddLinear f)
lemma odd_basis_map {L N M:ℕ}(f:Ix N→Mat M ℂ)(p:Odd L N):
    oddLinear f (DerivativeFermion.basis p)=∑r:Ix M,(f p.2 r.1 r.2) • DerivativeFermion.basis (p.1,r):=by
  have E:DerivativeFermion.basis p=(Pi.basisFun ℂ (Odd L N)) p:=by
    ext i
    simp [DerivativeFermion.basis,Pi.basisFun_apply]
  rw [E,oddLinear,Module.Basis.constr_basis]

def tensorColorMap {K L N M:ℕ}(f:Ix N→Mat M ℂ):TPoly K L N→ₐ[ℂ]TPoly K L M:=
  Algebra.TensorProduct.map (evenMap f) (oddMap f)
def colorMap {K L N M:ℕ}(f:Ix N→Mat M ℂ):Mix K L N→ₗ[ℂ]Mix K L M:=
  (fockTensor K L M).symm.toLinearMap.comp
    ((tensorColorMap f).toLinearMap.comp (fockTensor K L N).toLinearMap)

theorem tensor_gen_map {K L N M:ℕ}(f:Ix N→Mat M ℂ)(p:MMode K L N):
    tensorColorMap f (gen p)=∑r:Ix M,(f p.2 r.1 r.2) • gen (p.1,r):=by
  rcases p with ⟨a,i,j⟩
  cases a with
  | inl a=>
    simp only [tensorColorMap,gen,Algebra.TensorProduct.map_tmul,evenMap,MvPolynomial.aeval_X,
      map_one,evenImage,TensorProduct.sum_tmul,TensorProduct.smul_tmul']
  | inr a=>
    simp only [tensorColorMap,gen,Algebra.TensorProduct.map_tmul,map_one,map_smul,oddMap,
      DerivativeFermion.χ,ExteriorAlgebra.map_apply_ι,odd_basis_map,map_sum,smul_sum,
      TensorProduct.tmul_sum,TensorProduct.tmul_smul]
    apply sum_congr rfl
    intro r _
    rw [smul_comm]
    rfl

lemma tensor_color_apply {K L N M:ℕ}(f:Ix N→Mat M ℂ)(v:Mix K L N):
    fockTensor K L M (colorMap f v)=tensorColorMap f (fockTensor K L N v):=by
  simp [colorMap]
lemma color_vacuum {K L N M:ℕ}(f:Ix N→Mat M ℂ):
    colorMap f (vacuum K L N)=vacuum K L M:=by
  apply (fockTensor K L M).injective
  rw [tensor_color_apply,tensor_vacuum,map_one,tensor_vacuum]

theorem color_create {K L N M:ℕ}(f:Ix N→Mat M ℂ)(p:MMode K L N)(v:Mix K L N):
    colorMap f (create p v)=∑r:Ix M,(f p.2 r.1 r.2) • create (p.1,r) (colorMap f v) :=by
  apply (fockTensor K L M).injective
  rw [tensor_color_apply,tensor_create,map_mul,tensor_gen_map,sum_mul]
  simp only [map_sum,map_smul,tensor_create,tensor_color_apply,smul_mul_assoc]

theorem center_is_actual {K L N:ℕ}(w:Word K L N):
    colorMap (PE (1/(N:ℂ))) (wordState w)=suWordState w:=by
  induction w with
  | nil=>simp [wordState,suWordState,color_vacuum]
  | cons p w IH=>
    rw [wordState,color_create,IH,suWordState]
    simp [suCreator,projectedMode,modeLinear,Cmat]

#print axioms tensor_gen_map
#print axioms color_create
#print axioms center_is_actual
end AdS5CFT4.SUSY.FullMixed
