import AdS5CFT4.SUSY.TwistorIncidence

/-! # All pseudo-unitary twistors give causal conformal maps of the affine chart
For any G†HG=H (in particular any SU(2,2) matrix), act on the *actual*
isotropic two-plane. Where its lower block is invertible it is again a unique
real Minkowski point. Null separation is preserved in both directions, without
assuming an a priori classification of global conformal transformations. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super
open scoped Matrix
open AdS5CFT4.SUSY.Conformal

def upper (G : TMat) (X : Bispinor) := G.toBlocks₁₁*(Complex.I • X)+G.toBlocks₁₂
def lower (G : TMat) (X : Bispinor) := G.toBlocks₂₁*(Complex.I • X)+G.toBlocks₂₂
def mobius (G : TMat) (X : Bispinor) : Bispinor := (-Complex.I) • (upper G X*(lower G X)⁻¹)
def pseudoUnitary (G : TMat) : Prop := Gᴴ*H*G=H

theorem graph_action (G : TMat) (X : Bispinor) :
    G*graph X=Matrix.fromRows (upper G X) (lower G X) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks G]
  simp [graph,upper,lower,Matrix.fromBlocks_mul_fromRows]

theorem mobius_graph (G : TMat) {X : Bispinor} (hl : (lower G X).det≠0) :
    graph (mobius G X)=(G*graph X)*(lower G X)⁻¹ := by
  rw [graph_action,Matrix.fromRows_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hl)]
  simp [graph,mobius,smul_smul]

theorem inverse_graph (G : TMat) {X : Bispinor} (hl : (lower G X).det≠0) :
    graph (mobius G X)*lower G X=G*graph X := by
  rw [mobius_graph G hl,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hl),
    Matrix.mul_one]

theorem gram_covariance {G : TMat} (hG : pseudoUnitary G) (U : Matrix T4 S2 ℂ)
    (L : Bispinor) : ((G*U)*L)ᴴ*H*((G*U)*L)=Lᴴ*(Uᴴ*H*U)*L := by
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H G,← Matrix.mul_assoc Gᴴ (H*G)]
  have e : Gᴴ*(H*G)=H := (Matrix.mul_assoc ..).symm.trans hG
  rw [e]

theorem mobius_minkowski {G : TMat} (hG : pseudoUnitary G) (x : Vec)
    (h : (lower G (sigma x)).det≠0) :
    sigma (coords (mobius G (sigma x)))=mobius G (sigma x) := by
  have hh : (graph (mobius G (sigma x)))ᴴ*H*graph (mobius G (sigma x))=0 := by
    rw [mobius_graph G h,gram_covariance hG,graph_isotropic,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨y,hy,-⟩ := (isotropic_iff_minkowski _).mp hh
  rw [← hy,coords_sigma]

theorem graph_image (G : TMat) {X : Bispinor} (h : (lower G X).det≠0) :
    twPoint (mobius G X)=G.mulVec '' twPoint X := by
  ext T
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨graph X *ᵥ ((lower G X)⁻¹ *ᵥ u),⟨_,rfl⟩,?_⟩
    rw [mobius_graph G h,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    refine ⟨lower G X *ᵥ v,?_⟩
    rw [Matrix.mulVec_mulVec,inverse_graph G h,Matrix.mulVec_mulVec]

private theorem vector_injective {G : TMat} (hG : pseudoUnitary G) :
    Function.Injective G.mulVec := by
  have hinv : (H*(Gᴴ*H))*G=1 := by rw [Matrix.mul_assoc,hG,Hsq]
  intro u v e
  have a:= congrArg (H*(Gᴴ*H)).mulVec e
  simpa only [Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec] using a

private theorem incident_images {G : TMat} (hG : pseudoUnitary G) (A B : Set (T4→ℂ)) :
    (∃ t : T4→ℂ, t≠0 ∧ t∈G.mulVec '' A ∧ t∈G.mulVec '' B) ↔
    ∃ t : T4→ℂ, t≠0 ∧ t∈A ∧ t∈B := by
  constructor
  · rintro ⟨_,hn,⟨a,ha,rfl⟩,⟨b,hb,eq⟩⟩
    have bb := vector_injective hG eq
    subst b
    exact ⟨a,fun h ↦ hn (by rw [h,Matrix.mulVec_zero]),ha,hb⟩
  · rintro ⟨a,ha,he,hf⟩
    refine ⟨G *ᵥ a,fun e ↦ ha (vector_injective hG ?_),⟨a,he,rfl⟩,⟨a,hf,rfl⟩⟩
    simpa using e

def minkowskiMap (G : TMat) (x : Vec) : Vec := coords (mobius G (sigma x))

theorem preserves_null_separation {G : TMat} (hG : pseudoUnitary G) (x y : Vec)
    (hx : (lower G (sigma x)).det≠0) (hy : (lower G (sigma y)).det≠0) :
    let d := minkowskiMap G x-minkowskiMap G y
    dot d d=0 ↔ dot (x-y) (x-y)=0 := by
  dsimp only [minkowskiMap]
  rw [null_iff_incident,null_iff_incident,mobius_minkowski hG x hx,mobius_minkowski hG y hy,
    graph_image G hx,graph_image G hy,incident_images hG]

#print axioms mobius_minkowski
#print axioms preserves_null_separation
end AdS5CFT4.SUSY.Super
