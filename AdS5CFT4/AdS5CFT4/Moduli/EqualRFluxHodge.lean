import AdS5CFT4.Moduli.D3RRStress
/-! Pure-electric equal R-charge vector uplift, using the standard
Xi=1 equal Cartan IIB five-form. Orientation agrees with the
independently verified D3 throat: F₅=(4/L)(vol_I−vol_B)
+1/√3[*₅F ∧ J_L − F ∧ J_L ∧ θ]. Here J_L=e⁵∧e⁶+e⁷∧e⁸
in a horizontal orthonormal frame, θ=e⁹, electric F=E e⁰∧e¹.
The Lorentzian *₅F=−E e²∧e³∧e⁴. Thus the four mixed
coefficients below are all −E/√3; their Hodge relation is checked
against every five-form using the actual earlier D3 Hodge metric.
This is not the arbitrary three-charge all-EOM truncation. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open IIB.RR Finset Real
open scoped BigOperators

def M1:Sub 5:=⟨{2,3,4,5,6},by decide⟩
def M2:Sub 5:=⟨{2,3,4,7,8},by decide⟩
def N1:Sub 5:=comp5 M1
def N2:Sub 5:=comp5 M2

theorem exact_mixed_orientation:
    N1.val={0,1,7,8,9} ∧ N2.val={0,1,5,6,9} ∧
    shuffle M1.val N1.val=1 ∧ shuffle N1.val M1.val= -1 ∧
    raising M1=1 ∧ raising N1= -1 ∧
    shuffle M2.val N2.val=1 ∧ shuffle N2.val M2.val= -1 ∧
    raising M2=1 ∧ raising N2= -1:=by decide

def pairGen(I:Sub 5):Form 5:=fun J=>volumeGen I J+volumeGen (comp5 I) J
theorem pair_selfdual(I:Sub 5)
    (a:shuffle I.val (comp5 I).val=1)
    (b:shuffle (comp5 I).val I.val= -1)
    (c:raising I=1)(d:raising (comp5 I)= -1):
    HodgePair (pairGen I) (pairGen I):=by
  intro α
  have W:wedgeTop α (pairGen I)=wedgeTop α (volumeGen I)+wedgeTop α (volumeGen (comp5 I)):=by
    simp only [wedgeTop,pairGen,mul_add,Finset.sum_add_distrib]
  have E:inducedInner α (pairGen I)=inducedInner α (volumeGen I)+inducedInner α (volumeGen (comp5 I)):=by
    simp only [inducedInner,pairGen,mul_add,Finset.sum_add_distrib]
  rw [W,E,wedge_vol,wedge_vol,inner_vol,inner_vol,involute,a,b,c,d]
  norm_num
  ring

private lemma coeff_sum(e:ℝ)(p q:Sub 5→ℝ):
    (∑I:Sub 5,p I*(e*q I))=e*∑I:Sub 5,p I*q I:=by
  rw [mul_sum];apply sum_congr rfl;intro I _;ring
def liftedFive(f e:ℝ):Form 5:=fun I=>F5 f I-e*(pairGen M1 I+pairGen M2 I)
theorem lifted_selfdual (f e:ℝ):HodgePair (liftedFive f e) (liftedFive f e):=by
  obtain ⟨_,_,a,b,c,d,A,B,C,D⟩:=exact_mixed_orientation
  intro α
  have h1:=pair_selfdual M1 a b c d α
  have h2:=pair_selfdual M2 A B C D α
  have h0:=star_selfdual f α
  have W:wedgeTop α (liftedFive f e)=wedgeTop α (F5 f)-
      e*(wedgeTop α (pairGen M1)+wedgeTop α (pairGen M2)):=by
    unfold wedgeTop liftedFive
    simp only [mul_sub,Finset.sum_sub_distrib,mul_add,Finset.sum_add_distrib]
    rw [coeff_sum,coeff_sum]
  have E:inducedInner α (liftedFive f e)=inducedInner α (F5 f)-
      e*(inducedInner α (pairGen M1)+inducedInner α (pairGen M2)):=by
    unfold inducedInner liftedFive
    simp only [mul_sub,Finset.sum_sub_distrib,mul_add,Finset.sum_add_distrib]
    rw [coeff_sum,coeff_sum]
  rw [W,E,h0,h1,h2]

def fiveSlot(a:Fin 6):Sub 5:=![S5,A5,M1,N1,M2,N2] a
def fiveCoeff(f e:ℝ)(a:Fin 6):ℝ:=![f,-f,-e,-e,-e,-e] a
theorem actual_sparse_five(f e:ℝ)(I:Sub 5):
    liftedFive f e I=∑a:Fin 6,fiveCoeff f e a*volumeGen (fiveSlot a) I:=by
  simp [liftedFive,F5,pairGen,fiveSlot,fiveCoeff,N1,N2,Fin.sum_univ_succ]
  ring

def canonicalFive(L E:ℝ):Form 5:=liftedFive (4/L) (E/sqrt 3)
theorem canonical_five_selfdual(L E:ℝ):HodgePair (canonicalFive L E) (canonicalFive L E):=
  lifted_selfdual _ _

#print axioms exact_mixed_orientation
#print axioms canonical_five_selfdual
#print axioms actual_sparse_five
end AdS5CFT4.Moduli.EqualR
