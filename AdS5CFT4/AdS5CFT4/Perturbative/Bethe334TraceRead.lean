import AdS5CFT4.Perturbative.Bethe334Faces
import AdS5CFT4.Perturbative.BetheTwoTailoring

/-! Connect all the new flavor charts to actual matrix trace
polynomials. The two cubic orientations form the symmetric
BPS descendants in their respective three mutually null
flavor directions. The length-four polynomial is the selected
nonprotected coordinate wave, alternating trace minus adjacent
trace; the full color integral is not supplied by tailoring. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Bethe334
open Finset Matrix MeasureTheory
open AdS5CFT4.Protected.Nonextremal334
  (Label Color field cyclic flavor colorParts joinColor term3 term4 actual_trace3 actual_trace4)
open AdS5CFT4.Protected.Gaussian (ensemble)
open scoped Classical ComplexConjugate

def Aterm{N:ℕ}(a:Bool)(X:Label N→ℂ)(u:Fin 3→Fin N):ℂ:=
  if a then term3 (field X 0)ᴴ (field X 2)ᴴ (field X 1)ᴴ u
  else term3 (field X 0)ᴴ (field X 1)ᴴ (field X 2)ᴴ u
def Bterm{N:ℕ}(b:Bool)(X:Label N→ℂ)(u:Fin 3→Fin N):ℂ:=
  if b then term3 (field X 0) (field X 2)ᴴ (field X 1)ᴴ u
  else term3 (field X 0) (field X 1)ᴴ (field X 2)ᴴ u
def Cterm{N:ℕ}(c:Bool)(X:Label N→ℂ)(u:Fin 4→Fin N):ℂ:=
  if c then term4 (field X 1) (field X 2) (field X 1) (field X 2) u
  else term4 (field X 1) (field X 1) (field X 2) (field X 2) u

def Atrace{N:ℕ}(a:Bool)(X:Label N→ℂ):ℂ:=
  if a then trace ((field X 0)ᴴ*(field X 2)ᴴ*(field X 1)ᴴ)
  else trace ((field X 0)ᴴ*(field X 1)ᴴ*(field X 2)ᴴ)
def Btrace{N:ℕ}(b:Bool)(X:Label N→ℂ):ℂ:=
  if b then trace (field X 0*(field X 2)ᴴ*(field X 1)ᴴ)
  else trace (field X 0*(field X 1)ᴴ*(field X 2)ᴴ)
def Ctrace{N:ℕ}(c:Bool)(X:Label N→ℂ):ℂ:=
  if c then trace (field X 1*field X 2*field X 1*field X 2)
  else trace (field X 1*field X 1*field X 2*field X 2)

lemma density_to_term{N:ℕ}(a b c:Bool)(X:Label N→ℂ)(u v:Fin 3→Fin N)(w:Fin 4→Fin N):
    density a b c (joinColor u v w) X=Aterm a X u*Bterm b X v*Cterm c X w:=by
  cases a <;>cases b <;>cases c <;>
    simp [density,plus,minus,ps,ms,cyclic,flavor,joinColor,field,Aterm,Bterm,Cterm,term3,term4,
      Fin.prod_univ_succ,Matrix.conjTranspose_apply,map_mul] <;> ring

theorem density_trace_sum{N:ℕ}(a b c:Bool)(X:Label N→ℂ):
    (∑u:Color N,density a b c u X)=Atrace a X*Btrace b X*Ctrace c X:=by
  rw [←Equiv.sum_comp (colorParts N).symm]
  simp only [Fintype.sum_prod_type]
  change (∑u:Fin 3→Fin N,∑v:Fin 3→Fin N,∑w:Fin 4→Fin N,density a b c (joinColor u v w) X)=_
  simp_rw [density_to_term]
  rw [show (∑u:Fin 3→Fin N,∑v:Fin 3→Fin N,∑w:Fin 4→Fin N,Aterm a X u*Bterm b X v*Cterm c X w)=
    (∑u:Fin 3→Fin N,Aterm a X u)*(∑v:Fin 3→Fin N,Bterm b X v)*(∑w:Fin 4→Fin N,Cterm c X w) by
      calc
        _=(∑u:Fin 3→Fin N,∑v:Fin 3→Fin N,(Aterm a X u*Bterm b X v)*(∑w:Fin 4→Fin N,Cterm c X w)):=by
          simp_rw [Finset.mul_sum]
        _=(∑u:Fin 3→Fin N,(Aterm a X u*(∑v:Fin 3→Fin N,Bterm b X v))*(∑w:Fin 4→Fin N,Cterm c X w)):=by
          apply sum_congr rfl;intro u hu
          rw [←Finset.sum_mul,←Finset.mul_sum]
        _=_:=by rw [←Finset.sum_mul,←Finset.sum_mul]]
  cases a <;>cases b <;>cases c <;>simp [Aterm,Bterm,Cterm,Atrace,Btrace,Ctrace,actual_trace3,actual_trace4]

theorem chart_trace(N:ℕ)(a b c:Bool):
    chart N a b c=∫X:Label N→ℂ,Atrace a X*Btrace b X*Ctrace c X ∂ensemble (Label N):=by
  unfold chart
  exact integral_congr_ae (Filter.Eventually.of_forall (density_trace_sum a b c))

theorem chart_trace_L1(N:ℕ)(a b c:Bool):
    Integrable (fun X:Label N→ℂ=>Atrace a X*Btrace b X*Ctrace c X) (ensemble (Label N)):=
  (chart_L1 N a b c).congr (Filter.Eventually.of_forall (density_trace_sum a b c))

def symA{N:ℕ}(X:Label N→ℂ):ℂ:=Atrace false X+Atrace true X
def symB{N:ℕ}(X:Label N→ℂ):ℂ:=Btrace false X+Btrace true X
def parentOp{N:ℕ}(z:ℂ)(X:Label N→ℂ):ℂ:=4*z*(Ctrace true X-Ctrace false X)

theorem chartSum_trace(N:ℕ)(c:Bool):
    chartSum N c=∫X:Label N→ℂ,symA X*symB X*Ctrace c X ∂ensemble (Label N):=by
  unfold chartSum
  simp_rw [chart_trace]
  rw [←integral_finsetSum _ (fun ab _=>chart_trace_L1 N ab.1 ab.2 c)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun X=>?_ )
  simp [Fintype.sum_prod_type,Fintype.sum_bool,symA,symB]
  ring

theorem sym_trace_L1(N:ℕ)(c:Bool):
    Integrable (fun X:Label N→ℂ=>symA X*symB X*Ctrace c X) (ensemble (Label N)):=by
  have H:Integrable (fun X:Label N→ℂ=>∑ab:Bool×Bool,Atrace ab.1 X*Btrace ab.2 X*Ctrace c X) (ensemble (Label N)):=
    integrable_finsetSum _ (fun ab _=>chart_trace_L1 N ab.1 ab.2 c)
  apply H.congr
  refine Filter.Eventually.of_forall (fun X=>?_ )
  simp [Fintype.sum_prod_type,Fintype.sum_bool,symA,symB]
  ring

theorem rawThree_trace(N:ℕ)(z:ℂ):
    rawThree N z=∫X:Label N→ℂ,symA X*symB X*parentOp z X ∂ensemble (Label N):=by
  unfold rawThree
  rw [chartSum_trace,chartSum_trace,←integral_sub (sym_trace_L1 N true) (sym_trace_L1 N false),←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun X=>by unfold parentOp;ring)

theorem measured_nonextremal_raw(N:ℕ)(z:ℂ):
    (∫X:Label N→ℂ,symA X*symB X*parentOp z X ∂ensemble (Label N))=8*z*((N:ℂ)^4-(N:ℂ)^2):=by
  rw [←rawThree_trace,rawThree_exact]
#print axioms density_trace_sum
#print axioms measured_nonextremal_raw
end AdS5CFT4.Perturbative.Bethe334
