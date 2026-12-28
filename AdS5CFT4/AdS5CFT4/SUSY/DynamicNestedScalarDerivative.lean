import AdS5CFT4.SUSY.DynamicNestedColor
import AdS5CFT4.Protected.KonishiN1CubicCenter
/-! Literal three-distinct-flavor scalar Bargmann polynomial
and its original normal-ordered three entry derivatives.
No variation of a trace-basis label: the actual polynomial's
third derivative has exactly the measured matrix-unit tensor. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Localization.MixedColor
open AdS5CFT4.Protected.KonishiN1
set_option backward.isDefEq.respectTransparency false
def Punit{N:ℕ}(p:UnitIndex N):Mat N:=Matrix.single p.1 p.2 1
def dm{N:ℕ}(a:Fin 3)(p:UnitIndex N)(A:Mat N):Mat N:=
 fun i j=>pderiv (a,p) (A i j)
lemma dm_mul{N:ℕ}(a:Fin 3)(p:UnitIndex N)(A B:Mat N):
 dm a p (A*B)=dm a p A*B+A*dm a p B:=by
 ext i j
 simp only [dm,Matrix.mul_apply,Matrix.add_apply,map_sum,pderiv_mul,Finset.sum_add_distrib]
lemma dm_sub{N:ℕ}(a:Fin 3)(p:UnitIndex N)(A B:Mat N):
 dm a p (A-B)=dm a p A-dm a p B:=by ext i j;simp [dm,map_sub]
lemma dm_trace{N:ℕ}(a:Fin 3)(p:UnitIndex N)(A:Mat N):
 pderiv (a,p) (trace A)=trace (dm a p A):=by simp [Matrix.trace,Matrix.diag,dm,map_sum]
lemma dm_letter{N:ℕ}(a b:Fin 3)(p:UnitIndex N):
 dm a p (letters N b)=if a=b then Punit p else 0:=by
 rcases p with ⟨i,j⟩
 ext k l
 change _ = _
 have H:dm a (i,j) (letters N b) k l=Pi.single (M:=fun _ : Fin 3×Fin N×Fin N=>Poly N) (a,i,j) 1 (b,k,l):=by
  change pderiv (a,(i,j)) (MvPolynomial.X (b,(k,l)))=_
  rw [pderiv_X]
 rw [H]
 by_cases E:(a=b ∧ i=k ∧ j=l)
 · rcases E with ⟨rfl,rfl,rfl⟩
   simp [Punit,Matrix.single]
 · by_cases T:a=b
   · subst b
     simp [Punit,Matrix.single,Pi.single_apply,Prod.mk.injEq,eq_comm, E]
   · simp [T,Pi.single_apply,Prod.mk.injEq,eq_comm]
lemma dm_unit{N:ℕ}(a:Fin 3)(p q:UnitIndex N):dm a p (Punit q)=0:=by
 ext i j
 simp [dm,Punit,Matrix.single,apply_ite]
lemma dm_zero{N:ℕ}(a:Fin 3)(p:UnitIndex N):dm a p (0:Mat N)=0:=by ext;simp [dm]
lemma dm_bracket{N:ℕ}(a:Fin 3)(p:UnitIndex N)(A B:Mat N):
 dm a p (bracket A B)=bracket (dm a p A) B+bracket A (dm a p B):=by
 unfold bracket
 rw [dm_sub,dm_mul,dm_mul]
 abel
lemma pd0{N:ℕ}(p:UnitIndex N):pderiv (0,p) (cubic N)=
 trace (Punit p*bracket (letters N 1) (letters N 2)):=by
 rw [cubic_actual,dm_trace,dm_mul,dm_bracket]
 simp only [dm_letter]
 norm_num [bracket]
lemma pd1{N:ℕ}(p q:UnitIndex N):pderiv (1,q) (pderiv (0,p) (cubic N))=
 trace (Punit p*bracket (Punit q) (letters N 2)):=by
 rw [pd0,dm_trace,dm_mul,dm_bracket,dm_unit]
 norm_num [dm_letter,bracket]
lemma pd2{N:ℕ}(p q r:UnitIndex N):pderiv (2,r) (pderiv (1,q) (pderiv (0,p) (cubic N)))=
 trace (Punit p*bracket (Punit q) (Punit r)):=by
 rw [pd1,dm_trace,dm_mul,dm_bracket,dm_unit,dm_unit]
 norm_num [dm_letter,bracket]
lemma Punit_map{N:ℕ}(p:UnitIndex N):Punit p=(unit p).map (MvPolynomial.C:ℂ→+*Poly N):=by
 ext i j
 by_cases H:p.1=i∧p.2=j <;>simp [Punit,unit,E,Matrix.single,H]
lemma coeff_const{N:ℕ}(p q r:UnitIndex N):
 trace (Punit p*bracket (Punit q) (Punit r))=MvPolynomial.C (coeff p q r):=by
 unfold bracket coeff br
 rw [Punit_map,Punit_map,Punit_map]
 rw [←Matrix.map_mul,←Matrix.map_mul,←Matrix.map_sub,←Matrix.map_mul]
 all_goals first | simp [Matrix.trace,Matrix.diag,map_sum] | exact map_sub _ _ _
def readCoef{N:ℕ}(a b c:Fin 3)(p q r:UnitIndex N)(P:Poly N):ℂ:=
 MvPolynomial.eval (fun _=>0) (pderiv (c,r) (pderiv (b,q) (pderiv (a,p) P)))
theorem actual_scalar_read{N:ℕ}(p q r:UnitIndex N):readCoef 0 1 2 p q r (cubic N)=coeff p q r:=by
 unfold readCoef;rw [pd2,coeff_const];simp
lemma read_swap12{N:ℕ}(a b c:Fin 3)(p q r:UnitIndex N)(P:Poly N):
 readCoef a b c p q r P=readCoef b a c q p r P:=by unfold readCoef;rw [pderiv_comm (b,q) (a,p)]
lemma read_swap23{N:ℕ}(a b c:Fin 3)(p q r:UnitIndex N)(P:Poly N):
 readCoef a b c p q r P=readCoef a c b p r q P:=by unfold readCoef;rw [pderiv_comm (c,r) (b,q)]
def eps3(a b c:Fin 3):ℂ:=
 if (a=0∧b=1∧c=2)∨(a=1∧b=2∧c=0)∨(a=2∧b=0∧c=1) then 1 else
 if (a=0∧b=2∧c=1)∨(a=2∧b=1∧c=0)∨(a=1∧b=0∧c=2) then -1 else 0
theorem actual_flavor_read{N:ℕ}(p q r:UnitIndex N):
 (∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,eps3 a b c*readCoef a b c p q r (cubic N))=6*coeff p q r:=by
 norm_num [eps3,Fin.sum_univ_three]
 have A:readCoef 0 2 1 p q r (cubic N)=coeff p r q:=by rw [read_swap23,actual_scalar_read]
 have B:readCoef 1 0 2 p q r (cubic N)=coeff q p r:=by rw [read_swap12,actual_scalar_read]
 have C1:readCoef 1 2 0 p q r (cubic N)=coeff r p q:=by
  rw [read_swap23,read_swap12,actual_scalar_read]
 have D:readCoef 2 0 1 p q r (cubic N)=coeff q r p:=by
  rw [read_swap12,read_swap23,actual_scalar_read]
 have E:readCoef 2 1 0 p q r (cubic N)=coeff r q p:=by
  rw [read_swap12,read_swap23,read_swap12,actual_scalar_read]
 have F:coeff q p r= -coeff p q r:= (coeff_cycle q p r).trans (by
   exact coeff_swap p r q)
 have G:coeff r q p= -coeff p q r:=(coeff_cycle r q p).trans F
 rw [actual_scalar_read,A,B,C1,D,E,F,G,←coeff_cycle p q r,←coeff_prev p q r]
 have H:coeff p r q= -coeff p q r:=coeff_swap p r q
 rw [H]
 ring
#print axioms actual_scalar_read
#print axioms actual_flavor_read
end AdS5CFT4.SUSY.DynamicNested
