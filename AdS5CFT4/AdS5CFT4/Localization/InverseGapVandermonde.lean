import AdS5CFT4.Localization.MatrixStein
import AdS5CFT4.Localization.InverseGapCycle
/-! # First and second genuine polynomial Vandermonde derivatives
At a pairwise distinct real configuration, the derivatives of the
actual finite product of linear differences read as the score sum
and its quadratic-minus-square-sum. The derivative formulas are
polynomial identities evaluated at the regular locus; integration
will not differentiate a singular inverse-gap field.
-/
noncomputable section
open Real MvPolynomial Finset
namespace AdS5CFT4.Localization.InverseGap
open MatrixStein

def edges(N:ℕ):Finset (Fin N×Fin N):=univ.filter (fun p↦p.1<p.2)
def edge{N:ℕ}(p:Fin N×Fin N):Poly N:=X p.2-X p.1
def sgn{N:ℕ}(i:Fin N)(p:Fin N×Fin N):ℝ:=(if i=p.2 then 1 else 0)-(if i=p.1 then 1 else 0)
def score{N:ℕ}(i:Fin N)(x:Fin N→ℝ)(p:Fin N×Fin N):ℝ:=sgn i p/(x p.2-x p.1)

theorem delta_flat(N:ℕ):delta N=∏p∈edges N,edge p:=by
  unfold edges delta edge
  rw [prod_filter,Fintype.prod_prod_type]
  congr 1
  funext i
  rw [←prod_filter]
  congr 1
  ext j
  simp

theorem eval_edge{N:ℕ}(x:Fin N→ℝ)(p:Fin N×Fin N):eval x (edge p)=x p.2-x p.1:=by simp [edge]

theorem edge_deriv{N:ℕ}(i:Fin N)(p:Fin N×Fin N):pderiv i (edge p)=C (sgn i p):=by
  simp [edge,sgn,pderiv_X,map_sub,Pi.single_apply,eq_comm]

theorem first_prod{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x)
    (i:Fin N)(s:Finset (Fin N×Fin N))(S:∀p∈s,p.1<p.2):
    eval x (pderiv i (∏p∈s,edge p))=
      eval x (∏p∈s,edge p)*(∑p∈s,score i x p):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert p s P ih=>
    have L:=ih (fun q Q↦S q (mem_insert_of_mem Q))
    have G:x p.2-x p.1≠0:=sub_ne_zero.mpr (fun E↦(S p (mem_insert_self ..)).ne (H E).symm)
    rw [prod_insert P,sum_insert P,pderiv_mul,map_add,map_mul,map_mul,edge_deriv,eval_C,L,map_mul,eval_edge]
    unfold score
    field_simp [G] <;>ring

theorem second_mul{N:ℕ}(i:Fin N)(p q:Poly N):
    pderiv i (pderiv i (p*q))=
      pderiv i (pderiv i p)*q+2*pderiv i p*pderiv i q+p*pderiv i (pderiv i q):=by
  rw [pderiv_mul,map_add,pderiv_mul,pderiv_mul]
  ring

theorem second_prod{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x)
    (i:Fin N)(s:Finset (Fin N×Fin N))(S:∀p∈s,p.1<p.2):
    eval x (pderiv i (pderiv i (∏p∈s,edge p)))=
      eval x (∏p∈s,edge p)*((∑p∈s,score i x p)^2-(∑p∈s,(score i x p)^2)):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert p s P ih=>
    have S':∀q∈s,q.1<q.2:=fun q Q↦S q (mem_insert_of_mem Q)
    have L:=ih S'
    have M:=first_prod H i s S'
    have G:x p.2-x p.1≠0:=sub_ne_zero.mpr (fun E↦(S p (mem_insert_self ..)).ne (H E).symm)
    rw [prod_insert P,sum_insert P,sum_insert P,second_mul]
    simp only [edge_deriv,pderiv_C,zero_mul,zero_add,map_add,map_mul,map_ofNat,eval_C,eval_edge,M,L]
    unfold score
    field_simp [G] <;>ring

theorem edges_lt{N:ℕ}(p:Fin N×Fin N)(P:p∈edges N):p.1<p.2:=(mem_filter.mp P).2

theorem delta_first{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x)(i:Fin N):
    eval x (pderiv i (delta N))=eval x (delta N)*(∑p∈edges N,score i x p):=by
  rw [delta_flat]
  exact first_prod H _ _ edges_lt

theorem delta_second{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x)(i:Fin N):
    eval x (pderiv i (pderiv i (delta N)))=
      eval x (delta N)*((∑p∈edges N,score i x p)^2-(∑p∈edges N,(score i x p)^2)):=by
  rw [delta_flat]
  exact second_prod H _ _ edges_lt
#print axioms delta_first
#print axioms delta_second
end AdS5CFT4.Localization.InverseGap
