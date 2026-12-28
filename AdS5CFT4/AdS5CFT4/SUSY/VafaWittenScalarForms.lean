import AdS5CFT4.SUSY.VafaWittenEmbedding
import AdS5CFT4.SUSY.KapustinWittenForms
/-! Decompose the actual skew internal 6 into the self-dual
three (symmetric left Weyl tensor) and three Lorentz singles,
under the Vafa–Witten SU(2)'_L. The Euclidean chiral
two-form ↔ symmetric spinor intertwiner is the standard
Spin(4) identification. Here both component spaces and
the actual transformation laws/reconstruction are proved. -/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.VafaWitten
open KapustinWitten
def symm(r s t:ℂ):TwoMat:=!![r,s;s,t]
lemma symm_transpose(r s t:ℂ):(symm r s t)ᵀ=symm r s t:=by
 ext i j;fin_cases i <;>fin_cases j <;>rfl
def tripletPolar(a b c:ℂ)(S:TwoMat):FourMat:=polar a b (c • singletEps+S)
theorem raw_decomposition(a b:ℂ)(Z:TwoMat):
 ∃!p:ℂ × (ℂ × ℂ × ℂ),
 polar a b Z=tripletPolar a b p.1 (symm p.2.1 p.2.2.1 p.2.2.2):=by
 refine ⟨((Z 0 1-Z 1 0)/2,(Z 0 0,(Z 0 1+Z 1 0)/2,Z 1 1)),?_,?_⟩
 · unfold tripletPolar
   congr 1
   ext i j;fin_cases i <;>fin_cases j <;>simp [singletEps,symm] <;>ring
 · rintro ⟨c,r,s,t⟩ h
   have h':Z=c • singletEps+symm r s t:=(Matrix.fromBlocks_inj.mp h).2.1
   have h00:=congrArg (fun X:TwoMat=>X 0 0) h'
   have h01:=congrArg (fun X:TwoMat=>X 0 1) h'
   have h10:=congrArg (fun X:TwoMat=>X 1 0) h'
   have h11:=congrArg (fun X:TwoMat=>X 1 1) h'
   simp [singletEps,symm] at h00 h01 h10 h11
   apply Prod.ext
   · change c=(Z 0 1-Z 1 0)/2;linear_combination (h10-h01)/2
   · apply Prod.ext
     · exact h00.symm
     · apply Prod.ext
       · change s=(Z 0 1+Z 1 0)/2;linear_combination -(h01+h10)/2
       · exact h11.symm
theorem triplet_transform(L:TwoMat)(h:special2 L)(a b c:ℂ)(S:TwoMat):
 spinVW L*tripletPolar a b c S*(spinVW L)ᵀ=tripletPolar a b c (L*S*Lᵀ):=by
 unfold spinVW tripletPolar
 rw [polar_spin4 L L _ _ _ h h]
 congr 1
 simp [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,epsilon_covariance,h.2]
theorem symmetric_preserved(L S:TwoMat)(h:Sᵀ=S):(L*S*Lᵀ)ᵀ=L*S*Lᵀ:=by
 simp [Matrix.transpose_mul,h,Matrix.mul_assoc]
/-- Actual self-dual 2-form slots in the oriented orthonormal
basis (01,02,03,12,13,23), already used for the GL twist. -/
def sdThree {V:Type*}[AddCommGroup V](b:Fin 3→V):Two V:=
 ![b 0,b 1,b 2,b 2,-b 1,b 0]
theorem sdThree_star {V:Type*}[AddCommGroup V](b:Fin 3→V):
 star2 (sdThree b)=sdThree b:=by
 funext i;fin_cases i <;>simp [star2,sdThree]
theorem sdThree_exact{V:Type*}[AddCommGroup V](B:Two V):
 star2 B=B↔∃!b:Fin 3→V,sdThree b=B:=by
 constructor
 · intro h
   refine ⟨![B 0,B 1,B 2],?_,?_⟩
   · have a:=congrFun h 5
     have b:=congrFun h 4
     have c:=congrFun h 3
     simp [star2] at a b c
     funext i;fin_cases i <;>simp [sdThree,a,b,c]
   · intro b E
     funext i;fin_cases i
     · simpa [sdThree] using congrFun E 0
     · simpa [sdThree] using congrFun E 1
     · simpa [sdThree] using congrFun E 2
 · rintro ⟨b,rfl,h⟩;exact sdThree_star b
#print axioms raw_decomposition
#print axioms triplet_transform
#print axioms sdThree_exact
end AdS5CFT4.SUSY.VafaWitten
