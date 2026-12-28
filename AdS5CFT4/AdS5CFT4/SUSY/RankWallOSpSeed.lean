import AdS5CFT4.SUSY.RankWallOSpAlgebra
/-! Exact identification of the actual rank-wall P/S spinor
family with the real odd carrier of osp(4|4). Both bases are
unitary; the tensor map is an isomorphism, so this comparison
is necessary and sufficient rather than a count of a subset.
-/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.Super.RankOSp
open IIBSpin IIBSpin.RankWall

abbrev OIndex:=F4×T4
def seedFrame:Matrix S16 OIndex ℂ:=sBasis ⊗ₖ aBasis
def oComponents(B:SpinFlavor):OIndex→ℂ:=fun p=>B p.2 p.1
def ospSeed(B:SpinFlavor):V16:=seedFrame *ᵥ oComponents B
lemma frame_gram:seedFrameᴴ*seedFrame=1:=by
 rw [seedFrame,Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,sBasis_gram,aBasis_gram,
  Matrix.one_kronecker_one]
lemma frame_inj:Function.Injective (fun v:OIndex→ℂ=>seedFrame *ᵥ v):=by
 intro v w E
 have H:=congrArg (fun x:V16=>seedFrameᴴ *ᵥ x) E
 rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,frame_gram,Matrix.one_mulVec,Matrix.one_mulVec] at H
lemma frame_surj:Function.Surjective (fun v:OIndex→ℂ=>seedFrame *ᵥ v):=by
 have E:Module.finrank ℂ (OIndex→ℂ)=Module.finrank ℂ V16:=by
  simp [OIndex,S16,F4,T4,S2,SchurKK.Spin,SchurKK.Two]
 exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank E (f:=seedFrame.mulVecLin)).mp frame_inj
lemma seed_surj:Function.Surjective ospSeed:=by
 intro v;rcases frame_surj v with ⟨w,hw⟩
 exact ⟨fun i j=>w (j,i),hw⟩
lemma mbar_kron{ι κ μ ν:Type*}(A:Matrix ι κ ℂ)(B:Matrix μ ν ℂ):
 mbar (A ⊗ₖ B)=mbar A ⊗ₖ mbar B:=by
 ext i j;rcases i with ⟨i,i'⟩;rcases j with ⟨j,j'⟩
 simp [mbar,Matrix.kronecker_apply,star_mul]
lemma theta_frame:(sTheta ⊗ₖ aTheta)*mbar seedFrame=seedFrame:=by
 rw [seedFrame,mbar_kron,←Matrix.mul_kronecker_mul,sBasis_real,aBasis_real]
lemma theta_intertwines(v:OIndex→ℂ):
 rankTheta (seedFrame *ᵥ v)=seedFrame *ᵥ conjV v:=by
 rw [theta_factor,conjV_mulVec,Matrix.mulVec_mulVec,theta_frame]
lemma coefficient_real(B:SpinFlavor):conjV (oComponents B)=oComponents B↔entryReal B:=by
 constructor
 · intro h;change mbar B=B;ext i j;exact congrFun h (j,i)
 · intro h;ext p;exact congrArg (fun M:SpinFlavor=>M p.2 p.1) h
theorem actual_seed_real(B:SpinFlavor):rankTheta (ospSeed B)=ospSeed B↔entryReal B:=by
 rw [ospSeed,theta_intertwines,frame_inj.eq_iff,coefficient_real]
theorem actual_odd_exact(v:V16):
 (∃a:WallMinus,∃p:WallPlus,v=MWjoin (a.val,p.val))↔
 ∃B:realOdd,ospSeed B.val=v:=by
 rw [←theta_real_family]
 constructor
 · intro H
   rcases seed_surj v with ⟨B,rfl⟩
   exact ⟨⟨B,(actual_seed_real B).mp H⟩,rfl⟩
 · rintro ⟨B,rfl⟩
   exact (actual_seed_real B.val).mpr B.property

#print axioms theta_frame
#print axioms actual_seed_real
#print axioms actual_odd_exact
end AdS5CFT4.SUSY.Super.RankOSp
