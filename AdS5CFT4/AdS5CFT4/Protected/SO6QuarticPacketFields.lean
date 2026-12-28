import AdS5CFT4.Protected.SO6WeightedWickPacket
import AdS5CFT4.Protected.SO6QuarticColorNetworks
/-! The literal two-flavor quartic trace operators in the canonical
physical generator coordinates are weighted Gaussian packets.
The same flavor layout applies to all four color tensors, including
the nonalternating and alternating one-trace structures. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def quartetEquiv(ι:Type*):(ι×ι×ι×ι)≃(Fin 4→ι) where
 toFun v:=![v.1,v.2.1,v.2.2.1,v.2.2.2]
 invFun u:=(u 0,u 1,u 2,u 3)
 left_inv v:=by rcases v with ⟨a,b,c,d⟩;rfl
 right_inv u:=by funext i;fin_cases i <;>rfl

lemma quartet_sum{R:Type*}[AddCommMonoid R](F:(Fin 4→ι)→R):
 (∑u:Fin 4→ι,F u)=∑a:ι,∑b:ι,∑c:ι,∑d:ι,F ![a,b,c,d]:=by
 rw [←Equiv.sum_comp (quartetEquiv ι)]
 simp only [Fintype.sum_prod_type,quartetEquiv]
 rfl

lemma reverse_four_sum{R:Type*}[AddCommMonoid R](F:ι→ι→ι→ι→R):
 (∑a:ι,∑b:ι,∑c:ι,∑d:ι,F a b c d)=∑d:ι,∑c:ι,∑b:ι,∑a:ι,F a b c d:=by
 let p : (ι×ι×ι×ι) ≃ (ι×ι×ι×ι) :=
   { toFun := fun v=>(v.2.2.2,v.2.2.1,v.2.1,v.1)
     invFun := fun v=>(v.2.2.2,v.2.2.1,v.2.1,v.1)
     left_inv := by intro v; rcases v with ⟨a,b,c,d⟩;rfl
     right_inv := by intro v; rcases v with ⟨a,b,c,d⟩;rfl }

 have H:=Equiv.sum_comp p (fun v=>F v.1 v.2.1 v.2.2.1 v.2.2.2)
 simp only [Fintype.sum_prod_type, p] at H
 exact H.symm

def flavors(s t:Fin 6):Fin 4→Fin 6:=![s,s,t,t]
def traceWord4(B:TraceBasis N ι)(a b c d:ι):ℂ:=(eGen B a*eGen B b*eGen B c*eGen B d).trace
def traceWord2(B:TraceBasis N ι)(a b:ι):ℂ:=(eGen B a*eGen B b).trace

def coeffA(B:TraceBasis N ι)(u:Fin 4→ι):ℂ:=traceWord4 B (u 0) (u 1) (u 2) (u 3)
def coeffB(B:TraceBasis N ι)(u:Fin 4→ι):ℂ:=traceWord4 B (u 0) (u 2) (u 1) (u 3)
def coeffC(B:TraceBasis N ι)(u:Fin 4→ι):ℂ:=traceWord2 B (u 0) (u 1)*traceWord2 B (u 2) (u 3)
def coeffE(B:TraceBasis N ι)(u:Fin 4→ι):ℂ:=traceWord2 B (u 0) (u 2)*traceWord2 B (u 1) (u 3)

def pktA(B:TraceBasis N ι)(s t:Fin 6):R ι:=weightedPacket (flavors s t) (coeffA B)
def pktB(B:TraceBasis N ι)(s t:Fin 6):R ι:=weightedPacket (flavors s t) (coeffB B)
def pktC(B:TraceBasis N ι)(s t:Fin 6):R ι:=weightedPacket (flavors s t) (coeffC B)
def pktE(B:TraceBasis N ι)(s t:Fin 6):R ι:=weightedPacket (flavors s t) (coeffE B)

lemma generator_trace4(B:TraceBasis N ι)(a b c d:ι):
 (gmat B a*gmat B b*gmat B c*gmat B d).trace=C (traceWord4 B a b c d):=by
 unfold gmat traceWord4 eGen
 rw [←map_mul,←map_mul,←map_mul]
 change (((eGen B a*eGen B b*eGen B c*eGen B d).map (MvPolynomial.C:ℂ→+*R ι)).trace)=_
 rw [←AddMonoidHom.map_trace]
 rfl
lemma generator_trace2(B:TraceBasis N ι)(a b:ι):
 (gmat B a*gmat B b).trace=C (traceWord2 B a b):=by
 unfold gmat traceWord2 eGen
 rw [←map_mul]
 change (((eGen B a*eGen B b).map (MvPolynomial.C:ℂ→+*R ι)).trace)=_
 rw [←AddMonoidHom.map_trace];rfl

theorem literal_A(B:TraceBasis N ι)(s t:Fin 6):
 pktA B s t=(phi B s*phi B s*phi B t*phi B t).trace:=by
 unfold pktA weightedPacket
 rw [quartet_sum]
 unfold phi
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,
  Matrix.trace_smul,smul_eq_mul,generator_trace4,jointWord,coeffA,flavors,Fin.prod_univ_succ,Finset.mul_sum]
 conv_rhs=>rw [reverse_four_sum]
 apply sum_congr rfl;intro a _
 apply sum_congr rfl;intro b _
 apply sum_congr rfl;intro c _
 apply sum_congr rfl;intro d _
 simp
 ring
theorem literal_B(B:TraceBasis N ι)(s t:Fin 6):
 pktB B s t=(phi B s*phi B t*phi B s*phi B t).trace:=by
 unfold pktB weightedPacket
 rw [quartet_sum]
 unfold phi
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,
  Matrix.trace_smul,smul_eq_mul,generator_trace4,jointWord,coeffB,flavors,Fin.prod_univ_succ,Finset.mul_sum]
 conv_rhs=>rw [reverse_four_sum]
 apply sum_congr rfl;intro a _
 rw [sum_comm]
 apply sum_congr rfl;intro b _
 apply sum_congr rfl;intro c _
 apply sum_congr rfl;intro d _
 simp
 ring

theorem literal_C(B:TraceBasis N ι)(s t:Fin 6):
 pktC B s t=(phi B s*phi B s).trace*(phi B t*phi B t).trace:=by
 unfold pktC weightedPacket
 rw [quartet_sum]
 unfold phi
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,
  Matrix.trace_smul,smul_eq_mul,generator_trace2,jointWord,coeffC,flavors,Fin.prod_univ_succ,Finset.sum_mul,Finset.mul_sum]
 conv_rhs=>rw [reverse_four_sum]
 apply sum_congr rfl;intro a _
 apply sum_congr rfl;intro b _
 apply sum_congr rfl;intro c _
 apply sum_congr rfl;intro d _
 simp only [map_mul]
 simp
 ring

theorem literal_E(B:TraceBasis N ι)(s t:Fin 6):
 pktE B s t=(phi B s*phi B t).trace*(phi B s*phi B t).trace:=by
 unfold pktE weightedPacket
 rw [quartet_sum]
 unfold phi
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,
  Matrix.trace_smul,smul_eq_mul,generator_trace2,jointWord,coeffE,flavors,Fin.prod_univ_succ,Finset.sum_mul,Finset.mul_sum]
 conv_rhs=>rw [reverse_four_sum]
 apply sum_congr rfl;intro a _
 rw [sum_comm]
 apply sum_congr rfl;intro b _
 apply sum_congr rfl;intro c _
 apply sum_congr rfl;intro d _
 simp only [map_mul]
 simp
 ring

theorem all_pair_symmetry(B:TraceBasis N ι)(s t:Fin 6):
 pktA B s t=pktA B t s ∧ pktB B s t=pktB B t s ∧ pktC B s t=pktC B t s ∧ pktE B s t=pktE B t s:=by
 rw [literal_A,literal_A,literal_B,literal_B,literal_C,literal_C,literal_E,literal_E]
 refine ⟨?_,?_,?_,?_⟩
 · rw [Matrix.mul_assoc (phi B s*phi B s),Matrix.mul_assoc (phi B t*phi B t),Matrix.trace_mul_comm]
 · rw [Matrix.trace_mul_comm (phi B s*phi B t*phi B s) (phi B t)]
   simp [Matrix.mul_assoc]
 · ring
 · rw [Matrix.trace_mul_comm (phi B s) (phi B t)]

#print axioms literal_A
#print axioms literal_B
#print axioms literal_C
#print axioms literal_E
#print axioms all_pair_symmetry
end AdS5CFT4.Protected.RectangularGram
