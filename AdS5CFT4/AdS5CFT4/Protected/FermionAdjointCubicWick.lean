import AdS5CFT4.Protected.FermionAdjointTrace
/-! Genuine triple CAR matrix element for the single-spin adjoint
fermion trace. The six signed Wick pairings follow from literal
ordered creation and left contraction, not independent bosons. -/
noncomputable section
namespace AdS5CFT4.Protected.FermionTrace
open AdS5CFT4.Protected.Gaugino Matrix Finset
open scoped Classical BigOperators

def triple {N:ℕ}(p q r:Color N):Fock N:=create (colorMode p) (pair (colorMode q) (colorMode r))
def tripleBra {N:ℕ}(p q r:Color N):Fock N→ₗ[ℂ]Fock N:=
 (remove (colorMode r)).comp ((remove (colorMode q)).comp (remove (colorMode p)))

lemma modeKr {N:ℕ}(p q:Color N):kr (colorMode p) (colorMode q)=kr p q:=by
 simp [kr,mode_eq]

lemma remove_triple {d:ℕ}(a x y z:Mode d):
 remove a (create x (pair y z))=kr a x • pair y z-kr a y • pair x z+kr a z • pair x y:=by
 rw [car]
 unfold pair
 rw [car,oneWick]
 simp only [create, mul_sub, mul_smul_comm]
 -- keep the left-contraction sign exactly
 abel

/-- The original signed determinant of the free CAR pairing. -/
def determinant3 {N:ℕ}(p q r x y z:Color N):ℂ:=
 kr p x*(kr q y*kr r z-kr q z*kr r y)
 -kr p y*(kr q x*kr r z-kr q z*kr r x)
 +kr p z*(kr q x*kr r y-kr q y*kr r x)

lemma determinant_symmetric {N:ℕ}(p q r x y z:Color N):
 determinant3 p q r x y z=determinant3 x y z p q r:=by
 unfold determinant3
 rw [kr_transpose p x,kr_transpose p y,kr_transpose p z,
     kr_transpose q x,kr_transpose q y,kr_transpose q z,
     kr_transpose r x,kr_transpose r y,kr_transpose r z]
 ring

theorem actual_triple_Wick {N:ℕ}(p q r x y z:Color N):
 tripleBra p q r (triple x y z)=determinant3 p q r x y z • (1:Fock N):=by
 unfold tripleBra triple determinant3
 simp only [LinearMap.comp_apply,remove_triple,map_add,map_sub,map_smul,pairWick,smul_smul,modeKr,←add_smul,←sub_smul]

def traceBra(N:ℕ):Fock N→ₗ[ℂ]Fock N:=
 ∑i:Fin N,∑j:Fin N,∑k:Fin N,tripleBra (i,j) (j,k) (k,i)

lemma true_trace_cube(N:ℕ):
 traceWord N 3=∑i:Fin N,∑j:Fin N,∑k:Fin N,triple (i,j) (j,k) (k,i):=by
 unfold traceWord
 rw [show (3:ℕ)=2+1 by decide,pow_succ',show (2:ℕ)=1+1 by decide,pow_succ',pow_one]
 simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,mul_sum,triple,pair,create,mat,gen]

theorem actual_trace_cube_Wick(N:ℕ):
 traceBra N (traceWord N 3)=
 (∑i:Fin N,∑j:Fin N,∑k:Fin N,∑a:Fin N,∑b:Fin N,∑c:Fin N,
   determinant3 (i,j) (j,k) (k,i) (a,b) (b,c) (c,a)) • (1:Fock N):=by
 rw [true_trace_cube]
 unfold traceBra
 simp only [LinearMap.sum_apply,map_sum,actual_triple_Wick]
 simp_rw [←sum_smul]
 apply congrArg (fun z:ℂ=>z • (1:Fock N))
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _
 apply sum_congr rfl;intro k _
 apply sum_congr rfl;intro a _
 apply sum_congr rfl;intro b _
 apply sum_congr rfl;intro c _
 exact determinant_symmetric _ _ _ _ _ _

#print axioms actual_triple_Wick
#print axioms true_trace_cube
#print axioms actual_trace_cube_Wick
end AdS5CFT4.Protected.FermionTrace
