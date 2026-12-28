import AdS5CFT4.SUSY.DynamicNestedReverseRead
/-! Exact selected reverse SOURCE via independent full Bargmann
bra read on every scalar polynomial. No two-state fit. The
cubic derivative projects onto its entire appropriate
three-distinct-flavor scalar degree; all other polynomial
degrees are killed by the vacuum derivative. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Localization.MixedColor
open AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Protected.Gaussian (inner)
set_option backward.isDefEq.respectTransparency false
def CS{N:ℕ}(a b c:Fin 3)(P:Poly N):ℂ:=
 ∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,
 coeff p q r*readCoef a b c p q r P
lemma coeff_swap12{N:ℕ}(p q r:UnitIndex N):coeff q p r= -coeff p q r:=
 (coeff_cycle q p r).trans (coeff_swap p r q)
lemma CS_swap12{N:ℕ}(a b c:Fin 3)(P:Poly N):CS b a c P= -CS a b c P:=by
 unfold CS
 rw [Finset.sum_comm]
 have E(p q r:UnitIndex N):
   coeff q p r*readCoef b a c q p r P= -(coeff p q r*readCoef a b c p q r P):=by
    rw [coeff_swap12,read_swap12 b a c q p r,neg_mul]
 simp_rw [E,Finset.sum_neg_distrib]
lemma CS_swap23{N:ℕ}(a b c:Fin 3)(P:Poly N):CS a c b P= -CS a b c P:=by
 unfold CS
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro p _
 rw [Finset.sum_comm]
 have E(q r:UnitIndex N):
   coeff p r q*readCoef a c b p r q P= -(coeff p q r*readCoef a b c p q r P):=by
    rw [coeff_swap p r q,read_swap23 a c b p r q,neg_mul]
 simp_rw [E,Finset.sum_neg_distrib]
lemma all_flavor_sum{N:ℕ}(P:Poly N):
 (∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,eps3 a b c*CS a b c P)=6*CS 0 1 2 P:=by
 norm_num [eps3,Fin.sum_univ_three]
 rw [CS_swap23 0 1 2,CS_swap12 0 1 2,CS_swap23 1 0 2,CS_swap12 0 2 1,
  CS_swap23 2 0 1,CS_swap12 0 2 1,CS_swap23 0 1 2,CS_swap12 0 1 2]
 ring
def R{N:ℕ}(p q r:UnitIndex N)(P:Poly N):ℂ:=
 ∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,eps3 a b c*readCoef a b c p q r P
lemma all_color_sum{N:ℕ}(P:Poly N):
 (∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r*R p q r P)=
 6*inner (cubic N) P:=by
 rw [cubic_bra_read,←show CS 0 1 2 P=∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,
  coeff p q r*readCoef 0 1 2 p q r P from rfl,←all_flavor_sum]
 -- bundle the color and flavor triples to make the whole finite
 -- contraction a single Fubini transpose.
 let X:=UnitIndex N×UnitIndex N×UnitIndex N
 let Y:=Fin 3×Fin 3×Fin 3
 let f:X→Y→ℂ:=fun x y=>coeff x.1 x.2.1 x.2.2*eps3 y.1 y.2.1 y.2.2*
   readCoef y.1 y.2.1 y.2.2 x.1 x.2.1 x.2.2 P
 calc
  _=∑x:X,∑y:Y,f x y:=by simp only [X,Y,f,R,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
  _=∑y:Y,∑x:X,f x y:=Finset.sum_comm
  _=_:=by simp only [X,Y,f,CS,Fintype.sum_prod_type,Finset.mul_sum,mul_left_comm,mul_assoc]
lemma sum3_read{ι A:Type*}[Fintype ι][AddCommMonoid A](f:ι×ι×ι→A):
 (∑x,f x)=∑p:ι,∑q:ι,∑r:ι,f (p,q,r):=by
 rw [Fintype.sum_prod_type]
 simp_rw [Fintype.sum_prod_type]
theorem exact_reverse_bra{N:ℕ}(hN:0<N)(P:Poly N):
 suBra N (rawD3 P)= (-(12*(N:ℂ))*inner (cubic N) P) • (1:Ferm N):=by
 let X:=UnitIndex N×UnitIndex N×UnitIndex N
 let Y:=Fin 2×Fin 2
 let f:X→Y→Ferm N:=fun x y=>R x.1 x.2.1 x.2.2 P •
   (eps2 y.1 y.2 • suBra N (traceLeft (Ψ N y.1) (nOdd (unit (dual x.1)) (unit (dual x.2.1)) (unit (dual x.2.2)) (Ψ N y.2))))
 calc
  _=∑y:Y,∑x:X,f x y:=by
   rw [rawD3]
   simp only [map_sum,map_smul]
   change _=∑y:Fin 2×Fin 2,∑x:UnitIndex N×UnitIndex N×UnitIndex N,f x y
   rw [Fintype.sum_prod_type]
   simp_rw [sum3_read (ι:=UnitIndex N)]
   apply Finset.sum_congr rfl;intro α _
   apply Finset.sum_congr rfl;intro β _
   rw [Finset.smul_sum]
   apply Finset.sum_congr rfl;intro p _
   rw [Finset.smul_sum]
   apply Finset.sum_congr rfl;intro q _
   rw [Finset.smul_sum]
   apply Finset.sum_congr rfl;intro r _
   change eps2 α β • (R p q r P • _) = R p q r P • (eps2 α β • _)
   exact smul_comm _ _ _
  _=∑x:X,∑y:Y,f x y:=Finset.sum_comm
  _=∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,
     R p q r P • ((-(2*(N:ℂ))*coeff p q r) • (1:Ferm N)):=by
      simp only [X,Y,f,Fintype.sum_prod_type,←Finset.smul_sum,spin_contract _ _ _ hN]
  _= (-(2*(N:ℂ))*(∑p:UnitIndex N,∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r*R p q r P)) • (1:Ferm N):=by
    simp only [smul_smul,Finset.mul_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl;intro p _
    apply Finset.sum_congr rfl;intro q _
    apply Finset.sum_congr rfl;intro r _
    congr 1;ring
  _=_:=by rw [all_color_sum];congr 1;ring
#print axioms exact_reverse_bra
end AdS5CFT4.SUSY.DynamicNested
