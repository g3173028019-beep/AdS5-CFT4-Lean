import AdS5CFT4.SUSY.GrassmannShort

/-! # Relative R-polarization incidence and shared odd symmetries
For two nonzero decomposable scalar bivectors the invariant R-contraction
vanishes exactly when their BPS planes have a common nonzero chiral flavour.
This projective incidence belongs to internal R-space, not physical null
separation of spacetime insertions. All planes and odd actions are concrete. -/
noncomputable section
namespace AdS5CFT4.SUSY.Polarized
open AdS5CFT4.SUSY.Scalar (FourByFour transform pf)
open AdS5CFT4.SUSY.ProjectiveSix (polar polar_transform)
open scoped Matrix

theorem blade_transform (A : FourByFour) (u v : RVector) :
    transform A (blade u v)=blade (A *ᵥ u) (A *ᵥ v) := by
  change A*(Matrix.vecMulVec u v-Matrix.vecMulVec v u)*A.transpose=
    Matrix.vecMulVec (A *ᵥ u) (A *ᵥ v)-Matrix.vecMulVec (A *ᵥ v) (A *ᵥ u)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,Matrix.vecMul_transpose]

def columns (u v a b : RVector) : FourByFour := fun i ↦ ![u i,v i,a i,b i]

theorem column_action (u v a b c : RVector) :
    columns u v a b *ᵥ c=c 0 • u+c 1 • v+c 2 • a+c 3 • b := by
  funext i; change (∑ j, columns u v a b i j*c j)=_
  simp [columns,Fin.sum_univ_four,Pi.smul_apply]; ring

/-- The basic invariant on two Grassmann polarizations is the determinant of
their four spanning vectors; change of either two-frame has the correct weight. -/
theorem polar_blades (u v a b : RVector) :
    polar (blade u v) (blade a b)=(columns u v a b).det := by
  let A:=columns u v a b
  have e (i : Fin 4) : A *ᵥ rBasis i=(![u,v,a,b]:Fin 4 → RVector) i := by
    fin_cases i <;> simp [A,rBasis] <;> rfl
  have h:=polar_transform A (blade (rBasis 0) (rBasis 1)) (blade (rBasis 2) (rBasis 3))
    (blade_skew ..) (blade_skew ..)
  have base : polar (blade (rBasis 0) (rBasis 1)) (blade (rBasis 2) (rBasis 3))=1 := by
    norm_num [polar,pf,blade,rBasis,Pi.single_apply]
  rw [blade_transform,blade_transform,e,e,e,e,base,mul_one] at h
  exact h

theorem independent_blade {u v : RVector} (huv : blade u v ≠ 0) {r s : ℂ} (h : r • u+s • v=0) :
    r=0 ∧ s=0 := by
  have x:=congrArg (fun w ↦ state w v) h
  have y:=congrArg (fun w ↦ state u w) h
  have xr : r • state u v=0 := by
    simpa [state,map_add,map_smul,add_mul,smul_mul_assoc,ExteriorAlgebra.ι_sq_zero] using x
  have ys : s • state u v=0 := by
    simpa [state,map_add,map_smul,mul_add,mul_smul_comm,ExteriorAlgebra.ι_sq_zero] using y
  exact ⟨(smul_eq_zero.mp xr).resolve_right (state_nonzero huv),(smul_eq_zero.mp ys).resolve_right (state_nonzero huv)⟩

theorem intersect_iff_det {u v a b : RVector} (huv : blade u v ≠ 0) (hab : blade a b ≠ 0) :
    (∃w:RVector, w≠0 ∧ w∈plane u v ∧ w∈plane a b) ↔ (columns u v a b).det=0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨w,hw,hw₁,hw₂⟩
    obtain ⟨r,s,h⟩:=Submodule.mem_span_pair.mp hw₁
    obtain ⟨t,z,g⟩:=Submodule.mem_span_pair.mp hw₂
    refine ⟨![r,s,-t,-z],?_,?_⟩
    · intro bad; apply hw
      have r0:=congrFun bad 0; have s0:=congrFun bad 1
      change r=0 at r0; change s=0 at s0
      simp [← h,r0,s0]
    · rw [column_action]
      change r • u+s • v+-t • a+-z • b=0
      rw [h,← g,neg_smul,neg_smul]; abel
  · rintro ⟨c,hc,zero⟩
    rw [column_action] at zero
    let w:=c 0 • u+c 1 • v
    have e : -(c 2 • a+c 3 • b)=w := by change _=c 0 • u+c 1 • v; abel_nf at zero ⊢; abel_nf; linear_combination -zero
    refine ⟨w,?_,Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩,Submodule.mem_span_pair.mpr ⟨-c 2,-c 3,by simpa [neg_smul,neg_add_rev,add_comm] using e⟩⟩
    intro hw
    obtain ⟨e0,e1⟩:=independent_blade huv hw
    have ab : c 2 • a+c 3 • b=0 := by rw [hw,neg_eq_zero] at e; exact e
    obtain ⟨e2,e3⟩:=independent_blade hab ab
    apply hc; funext i; fin_cases i <;> assumption

/-- For any chosen decompositions of nonzero null *bivector labels*, the
bilinear scalar R-invariant vanishes iff these two free states share a
nontrivial chiral annihilator. This does not compute their correlator. -/
theorem shared_chiral_iff {Y W : Source} {u v a b : RVector} (y : tensor Y=blade u v)
    (w : tensor W=blade a b) (hy : blade u v≠0) (hw : blade a b≠0) :
    (∃s:RVector, s≠0 ∧ wedge s (state u v)=0 ∧ wedge s (state a b)=0) ↔ dot6 Y W=0 := by
  simp_rw [all_chiral hy,all_chiral hw]
  rw [intersect_iff_det hy hw,← polar_blades,← y,← w,pairing_source]
  simp

#print axioms polar_blades
#print axioms shared_chiral_iff
end AdS5CFT4.SUSY.Polarized
