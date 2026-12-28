import AdS5CFT4.Protected.Nonextremal334Measured

/-! Identify the measured color charts with the literal traces
of actual complex matrices and their conjugate transposes.
Their polarization multiplicity follows by cyclicity of these
actual matrix words, not by a fitted color coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Nonextremal334
open Matrix Finset MeasureTheory
open scoped Classical ComplexConjugate

abbrev Mat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def field{N:ℕ}(X:Label N→ℂ)(f:Fin 3):Mat N:=fun i j=>X (f,i,j)
def firstTrace{N:ℕ}(X:Label N→ℂ):ℂ:=
 Matrix.trace (field X 0*field X 1*field X 1)
def secondTrace{N:ℕ}(X:Label N→ℂ):ℂ:=
 Matrix.trace ((field X 0)ᴴ*field X 2*field X 2)
def thirdTrace{N:ℕ}(alt:Bool)(X:Label N→ℂ):ℂ:=
 if alt then Matrix.trace ((field X 1)ᴴ*(field X 2)ᴴ*(field X 1)ᴴ*(field X 2)ᴴ)
 else Matrix.trace ((field X 1)ᴴ*(field X 1)ᴴ*(field X 2)ᴴ*(field X 2)ᴴ)

def joinColor{N:ℕ}(a b:Fin 3→Fin N)(c:Fin 4→Fin N):Color N:=
 ![a 0,a 1,a 2,b 0,b 1,b 2,c 0,c 1,c 2,c 3]
def colorParts(N:ℕ):Color N≃((Fin 3→Fin N)×(Fin 3→Fin N)×(Fin 4→Fin N)) where
 toFun u:=(![u 0,u 1,u 2],![u 3,u 4,u 5],![u 6,u 7,u 8,u 9])
 invFun t:=joinColor t.1 t.2.1 t.2.2
 left_inv:=by intro u;funext i;fin_cases i <;>rfl
 right_inv:=by
  rintro ⟨a,b,c⟩
  apply Prod.ext
  · funext i;fin_cases i <;>rfl
  · apply Prod.ext
    · funext i;fin_cases i <;>rfl
    · funext i;fin_cases i <;>rfl

def term3{N:ℕ}(A B C:Mat N)(a:Fin 3→Fin N):ℂ:=A (a 0) (a 1)*B (a 1) (a 2)*C (a 2) (a 0)
def term4{N:ℕ}(A B C D:Mat N)(a:Fin 4→Fin N):ℂ:=A (a 0) (a 1)*B (a 1) (a 2)*C (a 2) (a 3)*D (a 3) (a 0)
def thirdTerm{N:ℕ}(alt:Bool)(X:Label N→ℂ)(a:Fin 4→Fin N):ℂ:=
 if alt then term4 (field X 1)ᴴ (field X 2)ᴴ (field X 1)ᴴ (field X 2)ᴴ a
 else term4 (field X 1)ᴴ (field X 1)ᴴ (field X 2)ᴴ (field X 2)ᴴ a

def split3{ι:Type*}:(Fin 3→ι)≃ι×ι×ι where
 toFun a:=(a 0,a 1,a 2)
 invFun p:=![p.1,p.2.1,p.2.2]
 left_inv:=by intro a;funext i;fin_cases i <;>rfl
 right_inv:=by rintro ⟨a,b,c⟩;rfl
def split4{ι:Type*}:(Fin 4→ι)≃ι×ι×ι×ι where
 toFun a:=(a 0,a 1,a 2,a 3)
 invFun p:=![p.1,p.2.1,p.2.2.1,p.2.2.2]
 left_inv:=by intro a;funext i;fin_cases i <;>rfl
 right_inv:=by rintro ⟨a,b,c,d⟩;rfl

lemma actual_trace3{N:ℕ}(A B C:Mat N):
 (∑a:Fin 3→Fin N,term3 A B C a)=Matrix.trace (A*B*C):=by
 rw [←Equiv.sum_comp split3.symm]
 simp only [Fintype.sum_prod_type]
 change (∑ i:Fin N,∑ j:Fin N,∑ k:Fin N,A i j*B j k*C k i)=_
 unfold Matrix.trace
 simp only [Matrix.diag_apply,Matrix.mul_apply,sum_mul]
 apply sum_congr rfl
 intro i hi
 exact sum_comm.symm

lemma actual_trace4{N:ℕ}(A B C D:Mat N):
 (∑a:Fin 4→Fin N,term4 A B C D a)=Matrix.trace (A*B*C*D):=by
 rw [←Equiv.sum_comp split4.symm]
 simp only [Fintype.sum_prod_type]
 change (∑ i:Fin N,∑ j:Fin N,∑ k:Fin N,∑ l:Fin N,A i j*B j k*C k l*D l i)=_
 unfold Matrix.trace
 simp only [Matrix.diag_apply,Matrix.mul_apply,sum_mul]
 apply sum_congr rfl;intro i hi
 calc (∑j:Fin N,∑k:Fin N,∑l:Fin N,A i j*B j k*C k l*D l i)=
      (∑j:Fin N,∑l:Fin N,∑k:Fin N,A i j*B j k*C k l*D l i):=by
        apply sum_congr rfl;intro j hj;exact sum_comm
      _=(∑l:Fin N,∑j:Fin N,∑k:Fin N,A i j*B j k*C k l*D l i):=sum_comm
      _=_:=by apply sum_congr rfl;intro l hl;exact sum_comm

lemma actual_chart_term{N:ℕ}(alt:Bool)(X:Label N→ℂ)(a b:Fin 3→Fin N)(c:Fin 4→Fin N):
 chartDensity alt (joinColor a b c) X=
 term3 (field X 0) (field X 1) (field X 1) a *
 term3 (field X 0)ᴴ (field X 2) (field X 2) b * thirdTerm alt X c:=by
 cases alt <;>
 simp [chartDensity,holo,anti,hsite,asite,cyclic,flavor,joinColor,field,term3,term4,thirdTerm,
  Fin.prod_univ_succ,Matrix.conjTranspose_apply,map_mul]
 <;>ring

theorem color_trace_product{N:ℕ}(alt:Bool)(X:Label N→ℂ):
 (∑u:Color N,chartDensity alt u X)=firstTrace X*secondTrace X*thirdTrace alt X:=by
 rw [←Equiv.sum_comp (colorParts N).symm]
 simp only [Fintype.sum_prod_type]
 change (∑a:Fin 3→Fin N,∑b:Fin 3→Fin N,∑c:Fin 4→Fin N,chartDensity alt (joinColor a b c) X)=_
 simp_rw [actual_chart_term]
 let f:=fun a:Fin 3→Fin N=>term3 (field X 0) (field X 1) (field X 1) a
 let g:=fun b:Fin 3→Fin N=>term3 (field X 0)ᴴ (field X 2) (field X 2) b
 let h:=thirdTerm alt X
 have E:(∑a:Fin 3→Fin N,∑b:Fin 3→Fin N,∑c:Fin 4→Fin N,f a*g b*h c)=
  (∑a:Fin 3→Fin N,f a)*(∑b:Fin 3→Fin N,g b)*(∑c:Fin 4→Fin N,h c):=by
   calc
    (∑a:Fin 3→Fin N,∑b:Fin 3→Fin N,∑c:Fin 4→Fin N,f a*g b*h c)=
      (∑a:Fin 3→Fin N,∑b:Fin 3→Fin N,(f a*g b)*(∑c:Fin 4→Fin N,h c)):=by
       simp_rw [Finset.mul_sum]
    _=(∑a:Fin 3→Fin N,(f a*(∑b:Fin 3→Fin N,g b))*(∑c:Fin 4→Fin N,h c)):=by
      apply sum_congr rfl;intro a ha
      rw [←Finset.sum_mul,←Finset.mul_sum]
    _=_:=by rw [←Finset.sum_mul,←Finset.sum_mul]
 change (∑a:Fin 3→Fin N,∑b:Fin 3→Fin N,∑c:Fin 4→Fin N,f a*g b*h c)=_
 rw [E]
 unfold f g h firstTrace secondTrace
 rw [actual_trace3,actual_trace3]
 unfold thirdTerm thirdTrace
 cases alt <;>simp [actual_trace4]

theorem actual_trace_chart(N:ℕ)(alt:Bool):
 chart N alt=∫X:Label N→ℂ,firstTrace X*secondTrace X*thirdTrace alt X ∂Gaussian.ensemble (Label N):=by
 unfold chart;exact integral_congr_ae (Filter.Eventually.of_forall (color_trace_product alt))

theorem actual_trace_L1(N:ℕ)(alt:Bool):
 Integrable (fun X:Label N→ℂ=>firstTrace X*secondTrace X*thirdTrace alt X) (Gaussian.ensemble (Label N)):=
 (chart_absolute_L1 N alt).congr (Filter.Eventually.of_forall (color_trace_product alt))

#print axioms actual_chart_term
#print axioms color_trace_product
#print axioms actual_trace_chart
end AdS5CFT4.Protected.Nonextremal334
