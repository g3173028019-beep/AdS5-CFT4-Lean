import AdS5CFT4.Protected.CubicColorNetwork
import AdS5CFT4.Protected.FlavorWickWords

/-! Independent complex matrix Gaussian measure for the six labeled
propagators of a four-cubic colored graph. At each endpoint the actual
split trace tensor D supplies the color coefficient; negative endpoints
use conjugate-transposed ordered matrix coordinates. The integration
identifies only the two coordinates of the very same labeled line. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Finset MeasureTheory
open AdS5CFT4.Protected.FlavorWick (sew actual_sewing actual_L1)
open scoped Classical ComplexConjugate
abbrev LineColor(N:ℕ):=Fin 6→I N
abbrev LineEntry(N:ℕ):=Fin 6×I N
variable {N:ℕ}

def indexed(c:LineColor N):Fin 6→LineEntry N:=fun i=>(i,c i)

lemma unique_line_sew(c d:LineColor N):sew (indexed c) (indexed d)=if c=d then 1 else 0:=by
 unfold sew
 rw [sum_eq_single 1]
 · have E:indexed c∘(1:Equiv.Perm (Fin 6))=indexed d↔c=d:=by
    constructor
    · intro h;funext i;exact congrArg Prod.snd (congrFun h i)
    · rintro rfl;rfl
   by_cases h:c=d
   · rw [if_pos h,if_pos (E.mpr h)]
   · rw [if_neg h,if_neg (fun q=>h (E.mp q))]
 · intro p hp hne
   have E:indexed c∘p≠indexed d:=by
    intro h;apply hne;apply Equiv.ext;intro i
    exact congrArg Prod.fst (congrFun h i)
   simp [E]
 · simp

def density(w:LineColor N→LineColor N→ℂ)(X:LineEntry N→ℂ):ℂ:=
 ∑c:LineColor N,∑d:LineColor N,w c d*(conj (∏i:Fin 6,X (i,d i))*(∏i:Fin 6,X (i,c i)))

def measured(w:LineColor N→LineColor N→ℂ):ℂ:=∫X,density w X ∂Gaussian.ensemble (LineEntry N)

lemma actual_line_L1(w:LineColor N→LineColor N→ℂ)(c d:LineColor N):
 Integrable (fun X:LineEntry N→ℂ=>w c d*(conj (∏i:Fin 6,X (i,d i))*(∏i:Fin 6,X (i,c i)))) (Gaussian.ensemble (LineEntry N)):=
 (actual_L1 (indexed c) (indexed d)).const_mul _

theorem actual_six_measure(w:LineColor N→LineColor N→ℂ):measured w=∑c:LineColor N,w c c:=by
 unfold measured density
 rw [integral_finsetSum _ (fun c _=>integrable_finsetSum _ (fun d _=>actual_line_L1 w c d))]
 simp_rw [integral_finsetSum _ (fun d _=>actual_line_L1 w _ d),integral_const_mul]
 have H(c d:LineColor N):(∫X:LineEntry N→ℂ,conj (∏i:Fin 6,X (i,d i))*(∏i:Fin 6,X (i,c i)) ∂Gaussian.ensemble (LineEntry N))=
   if c=d then 1 else 0:=by
  change (∫X:LineEntry N→ℂ,conj (∏i:Fin 6,X (indexed d i))*(∏i:Fin 6,X (indexed c i)) ∂Gaussian.ensemble (LineEntry N))=_
  rw [actual_sewing,unique_line_sew]
  split_ifs <;>norm_num
 simp_rw [H]
 apply sum_congr rfl;intro c hc
 rw [sum_eq_single c]
 · simp
 · intro d hd hne;simp [Ne.symm hne]
 · simp

/-- Four original cubic vertices in the double-line graph. Positive and negative
copies of the same six edge labels remain independent until Wick integration. -/
def doubleWeight(c d:LineColor N):ℂ:=
 D (c 0) (c 3) (c 2)*D (swap (d 1)) (swap (d 2)) (swap (d 3))*
 (D (c 1) (c 5) (c 4)*D (swap (d 0)) (swap (d 4)) (swap (d 5)))

/-- Four original cubic vertices in the tetrahedral graph. -/
def tetraWeight(c d:LineColor N):ℂ:=
 D (c 0) (c 2) (swap (d 1))*D (swap (d 0)) (c 5) (swap (d 3))*D (c 1) (c 4) (swap (d 5))*D (swap (d 2)) (c 3) (swap (d 4))

lemma sum_cons{n:ℕ}{ι:Type*}[Fintype ι](f:(Fin (n+1)→ι)→ℂ):
 ∑x,f x=∑a:ι,∑b:Fin n→ι,f (Fin.cons a b):=by
 rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>ι)),Fintype.sum_prod_type]
 rfl

lemma sum_six{ι:Type*}[Fintype ι](f:(Fin 6→ι)→ℂ):
 ∑x,f x=∑a:ι,∑b:ι,∑c:ι,∑d:ι,∑e:ι,∑g:ι,f ![a,b,c,d,e,g]:=by
 simp_rw [sum_cons]
 simp only [Fintype.sum_unique]
 rfl

def swapEquiv(N:ℕ):I N≃I N:=Equiv.prodComm _ _

def alignedPair(i j:I N):ℂ:=∑u:I N,∑v:I N,D i v u*D (swap j) (swap u) (swap v)

lemma aligned_pair(i j:I N):alignedPair i j=pairKernel i j:=by
 unfold alignedPair pairKernel
 conv_lhs => rw [←Equiv.sum_comp (swapEquiv N)]
 rfl

/-- This is the actual measured graph and not a formal postulate for d-symbols. -/
theorem actual_double_measure:measured (doubleWeight (N:=N))=doubleNetwork N:=by
 rw [actual_six_measure,sum_six]
 unfold doubleNetwork
 simp_rw [←aligned_pair]
 unfold alignedPair
 simp_rw [sum_mul,mul_sum]
 rfl

/-- The physical measured six independent matrix lines of the tetrahedron. -/
theorem actual_tetra_measure:measured (tetraWeight (N:=N))=tetraNetwork N:=by
 rw [actual_six_measure,sum_six]
 unfold tetraNetwork triangleKernel
 simp_rw [mul_sum]
 change _=_
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj
 apply sum_congr rfl;intro k hk
 apply sum_congr rfl;intro u hu
 apply sum_congr rfl;intro w hw
 apply sum_congr rfl;intro v hv
 change D i k (swap j)*D (swap i) v (swap u)*D j w (swap v)*D (swap k) u (swap w)=_
 ring

#print axioms actual_six_measure
#print axioms actual_double_measure
#print axioms actual_tetra_measure
end AdS5CFT4.Protected.CubicColor
