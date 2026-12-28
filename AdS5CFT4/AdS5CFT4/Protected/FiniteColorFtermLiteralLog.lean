import AdS5CFT4.Perturbative.HolomorphicFtermVertex
import AdS5CFT4.Protected.BargmannLinearAdjoint
import AdS5CFT4.Perturbative.HHLMarginalIntegral
noncomputable section
namespace AdS5CFT4.Protected.FiniteColorFtermLiteral
open MvPolynomial Finset MeasureTheory
open AdS5CFT4.Protected.Gaussian (inner)
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (lift lift_X creation adjointRows measured_lift_adjoint inner_scalarL)
open AdS5CFT4.Perturbative.HolomorphicFterm
open AdS5CFT4.Protected.Witten
open AdS5CFT4.Perturbative.HHL (split symmetric_log)
open scoped Classical ComplexConjugate
abbrev Pol(α:Type*):=MvPolynomial α ℂ
abbrev Joint(α:Type*):=Pol (Fin 3×α)
variable {α:Type*}[Fintype α]
def tag(a:Fin 3):Pol α→ₐ[ℂ]Joint α:=rename (fun e=>(a,e))
def spread(S:Finset (Fin 3)):Pol α→ₐ[ℂ]Joint α:=aeval (fun e=>∑a∈S,X (a,e))
lemma tag_X(a:Fin 3)(e:α):tag a (X e)=X (a,e):=by simp [tag]
lemma spread_X(S:Finset (Fin 3))(e:α):spread S (X e)=∑a∈S,X (a,e):=aeval_X _ _
lemma tag_diff(a b:Fin 3)(hab:a≠b)(e:α)(P:Pol α):pderiv (a,e) (tag b P)=0:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp [tag]
 | add p q hp hq=>rw [map_add,map_add,hp,hq,add_zero]
 | mul_X p j hp=>rw [map_mul,pderiv_mul,hp,tag_X,pderiv_X];simp [Pi.single_apply,hab,Ne.symm hab]
lemma spread_diff_X(S:Finset (Fin 3))(a:Fin 3)(ha:a∈S)(e j:α):pderiv (a,e) (spread S (X j))=spread S (pderiv e (X j)):=by
 rw [spread_X,map_sum]
 by_cases h:e=j
 · subst j;simp only [pderiv_X,Pi.single_apply,eq_self,ite_true]
   rw [sum_eq_single a]
   · simp [spread]
   · intro b hb hba;simp [hba,Ne.symm hba]
   · exact fun H=>False.elim (H ha)
 · have E(b:Fin 3):pderiv (a,e) (X (b,j):Joint α)=0:=by simp [pderiv_X,h,Ne.symm h]
   simp_rw [E,sum_const_zero];simp [pderiv_X,h,Ne.symm h]
lemma spread_diff(S:Finset (Fin 3))(a:Fin 3)(ha:a∈S)(e:α)(P:Pol α):pderiv (a,e) (spread S P)=spread S (pderiv e P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp [spread]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p j hp=>rw [map_mul,pderiv_mul,hp,pderiv_mul,map_add,map_mul,map_mul,spread_diff_X S a ha e j]
lemma tagged_pderiv(a b:Fin 3)(hab:a≠b)(S:Finset (Fin 3))(ha:a∈S)(i:α)(Q G:Pol α):pderiv (a,i) (tag b Q*spread S G)=tag b Q*spread S (pderiv i G):=by rw [pderiv_mul,tag_diff a b hab,zero_mul,zero_add,spread_diff S a ha]

def rows(S:Finset (Fin 3))(e:α)(j:Fin 3×α):ℂ:=if j.1∈S∧j.2=e then 1 else 0
lemma spread_lift(S:Finset (Fin 3)):spread (α:=α) S=lift (rows S):=by
 apply MvPolynomial.algHom_ext;intro e
 rw [spread_X,lift_X,creation,Fintype.sum_prod_type]
 have E(a:Fin 3):(∑f:α,C (rows S e (a,f))*X (a,f):Joint α)=if a∈S then X (a,e) else 0:=by
  by_cases h:a∈S
  · rw [sum_eq_single e]
    · simp [rows,h]
    · intro f hf hne;simp [rows,h,hne]
    · simp
  · simp [rows,h]
 simp_rw [E];simp [sum_filter]
lemma erase_coordinate(S:Finset (Fin 3))(a:Fin 3)(e:α):lift (adjointRows (rows (α:=α) S)) (X (a,e))=if a∈S then (X e:Pol α) else 0:=by
 rw [lift_X,creation];by_cases h:a∈S
 · rw [sum_eq_single e]
   · simp [adjointRows,rows,h]
   · intro f hf hne;simp [adjointRows,rows,h,Ne.symm hne]
   · simp
 · simp [adjointRows,rows,h]
def sa:Finset (Fin 3):={0,2}
def sb:Finset (Fin 3):={1,2}
lemma measured_common(p q:Pol α):inner (spread sb p) (spread sa q)=inner p q:=by
 rw [spread_lift,measured_lift_adjoint]
 have E:(lift (adjointRows (rows (α:=α) sb))).comp (spread sa)=AlgHom.id ℂ (Pol α):=by
  apply MvPolynomial.algHom_ext;intro e
  change lift (adjointRows (rows sb)) (spread sa (X e))=X e
  rw [spread_X,map_sum];simp_rw [erase_coordinate]
  simp [sa,sb]
 exact congrArg (inner p) (congrArg (fun A:Pol α→ₐ[ℂ]Pol α=>A q) E)

variable {F ι:Type*}[Fintype F][LinearOrder F][Fintype ι][DecidableEq ι]
lemma remove_gen(a b:Fin 3)(hab:a≠b)(S:Finset (Fin 3))(ha:a∈S)(e:Gen F ι)(T:Joint (Coord F ι))(Q G:Poly F ι):
 inner (tag a (gen e)*T) (tag b Q*spread S G)=inner T (tag b Q*spread S (low e G)):=by
 simp only [gen,low,map_sum,map_sub,map_mul,Finset.sum_mul,sub_mul,mul_assoc,inner_sum_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,tag_X,actual_adjoint]
 simp_rw [tagged_pderiv a b hab S ha]
 simp only [Finset.mul_sum,mul_sub,inner_sum_right,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right]
def edgePair(e:Gen F ι)(p q:Poly F ι):ℂ:=inner (tag 0 (gen e)*spread sb p) (tag 1 (gen e)*spread sa q)
def triangle(p q:Poly F ι):ℂ:=∑e:Gen F ι,edgePair e p q
theorem edge_actual(e:Gen F ι)(p q:Poly F ι):edgePair e p q=inner (low e p) (low e q):=by
 unfold edgePair;rw [remove_gen 0 1 (by decide) sa (by decide)]
 have E:inner (tag 1 (gen e)*spread sa (low e q)) (spread sb p)=inner (spread sa (low e q)) (spread sb (low e p)):=by
  simpa only [map_one,one_mul] using remove_gen 1 0 (by decide) sb (by decide) e (spread sa (low e q)) 1 p
 rw [←inner_conj,E,inner_conj,measured_common]
theorem actual_color(p q:Poly F ι):triangle p q=inner (H p) q:=by unfold triangle;simp_rw [edge_actual];rw [actual_gram]

lemma eval_tag(a:Fin 3)(p:Pol α)(z:Fin 3×α→ℂ):eval z (tag a p)=eval (fun e=>z (a,e)) p:=by unfold tag;rw [eval_rename];rfl
lemma eval_spread(S:Finset (Fin 3))(p:Pol α)(z:Fin 3×α→ℂ):eval z (spread S p)=eval (fun e=>∑a∈S,z (a,e)) p:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [spread]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p j hp=>simp [map_mul,hp,spread_X,map_sum]
def localVertex(z:Fin 3×Coord F ι→ℂ):ℂ:=∑e:Gen F ι,conj (eval (fun j=>z (0,j)) (gen e))*eval (fun j=>z (1,j)) (gen e)
/-- Actual original matrix commutator in each flavor pair via actual_gen;
 the three-edge Wick measure has no self contractions. -/
theorem literal_triangle(p q:Poly F ι):triangle p q=∫z:Fin 3×Coord F ι→ℂ,localVertex z*conj (eval (fun j=>∑a∈sb,z (a,j)) p)*eval (fun j=>∑a∈sa,z (a,j)) q ∂AdS5CFT4.Protected.Gaussian.ensemble (Fin 3×Coord F ι):=by
 let l(e:Gen F ι):Joint (Coord F ι):=tag 0 (gen e)*spread sb p
 let r(e:Gen F ι):Joint (Coord F ι):=tag 1 (gen e)*spread sa q
 have E(e:Gen F ι):edgePair e p q=∫z,conj (eval z (l e))*eval z (r e) ∂AdS5CFT4.Protected.Gaussian.ensemble (Fin 3×Coord F ι):=rfl
 unfold triangle;simp_rw [E]
 rw [←integral_finsetSum _ (fun e _=>AdS5CFT4.Protected.Gaussian.integrable_pair (l e) (r e))]
 apply integral_congr_ae;filter_upwards [] with z
 unfold localVertex;rw [sum_mul,sum_mul]
 apply sum_congr rfl;intro e _
 simp only [l,r,map_mul,eval_tag,eval_spread];ring

def graphLog(p q:Poly F ι)(x y:E4)(g L:ℝ):ℝ:= -g^2*(1/(4*Real.pi^2))^2*(∫w:E4,split (Real.exp (-L)) (Real.exp L) x y w)*(triangle p q).re
theorem actual_integrated_log(p q:Poly F ι){x y:E4}(B:y≠x)(g L:ℝ)(hL:0≤L):graphLog p q x y g L= -g^2/(4*Real.pi^2)*L*(inner (H p) q).re:=by
 rw [graphLog,actual_color,symmetric_log B hL];field_simp [Real.pi_ne_zero] <;>ring

theorem actual_eigen_log(p:Poly F ι){x y:E4}(B:y≠x)(g L η:ℝ)(hL:0≤L)(hEig:H p=C (η:ℂ)*p)(N:inner p p=1):
 graphLog p p x y g L= -2*(g^2*η/(8*Real.pi^2))*L:=by
 rw [actual_integrated_log p p B g L hL,hEig,inner_scalarL,N]
 simp;ring
#print axioms edge_actual
#print axioms actual_color
#print axioms literal_triangle
#print axioms actual_integrated_log
#print axioms actual_eigen_log
end AdS5CFT4.Protected.FiniteColorFtermLiteral
