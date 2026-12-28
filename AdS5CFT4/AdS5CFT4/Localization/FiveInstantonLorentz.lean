import AdS5CFT4.Localization.TensorTorusHodge4
/-! # Genuine Lorentzian five-dimensional Yang–Mills instanton energy
Spatial two-form order is 01,02,03,23,13,12, with the ordinary Euclidean
orientation on the four spatial coordinates. One real color component
has F_{0,i+1}=e_i; the full Lorentz contraction includes all ordered
pairs. Tr(T_a T_b)=δ_ab/2 fixes the Yang–Mills coefficient 1/(4g²).
Physical context: 1012.2880, 1012.2882, 1110.2175 §2.1.
-/
open Matrix Finset Real
noncomputable section
namespace AdS5CFT4.Localization.FiveInstanton
open TensorTorus (F2 pairBasis pairSign wedge4)
abbrev Electric:=Fin 4→ℝ
abbrev Magnetic:=F2
def field5(e:Electric)(b:Magnetic):Fin 5→Fin 5→ℝ:=
  ![![0,e 0,e 1,e 2,e 3],
    ![-e 0,0,b 0,b 1,b 2],
    ![-e 1,-b 0,0,b 5,b 4],
    ![-e 2,-b 1,-b 5,0,b 3],
    ![-e 3,-b 2,-b 4,-b 3,0]]
def lorSign(i:Fin 5):ℝ:=if i=0 then -1 else 1
def eSq(e:Electric):ℝ:=∑i,e i^2
def bSq(b:Magnetic):ℝ:=∑i,b i^2
def lorContract(e:Electric)(b:Magnetic):ℝ:=
  ∑i:Fin 5,∑j:Fin 5,lorSign i*lorSign j*(field5 e b i j)^2
theorem field_skew(e:Electric)(b:Magnetic)(i j:Fin 5):
    field5 e b i j= -field5 e b j i:=by
  fin_cases i <;>fin_cases j <;>norm_num [field5]
theorem spatial_components(e:Electric)(b:Magnetic)(p:Fin 6):
    field5 e b (pairBasis p 0).succ (pairBasis p 1).succ=b p:=by
  fin_cases p <;>norm_num [field5,pairBasis]
theorem actual_lorentz_contract(e:Electric)(b:Magnetic):
    lorContract e b=2*(bSq b-eSq e):=by
  simp [lorContract,field5,lorSign,eSq,bSq,Fin.sum_univ_succ]
  ring
def lagColor(g:ℝ)(e:Electric)(b:Magnetic):ℝ:= -lorContract e b/(4*g^2)
theorem lag_color(g:ℝ)(e:Electric)(b:Magnetic):
    lagColor g e b=(eSq e-bSq b)/(2*g^2):=by
  rw [lagColor,actual_lorentz_contract]
  ring
def eShift(e:Electric)(i:Fin 4)(s:ℝ):Electric:=fun j↦e j+if j=i then s else 0
theorem actual_eShift(e:Electric)(i:Fin 4)(s:ℝ):eSq (eShift e i s)=eSq e+2*e i*s+s^2:=by
  fin_cases i <;>simp [eSq,eShift,Fin.sum_univ_succ] <;> ring
def momentum(g:ℝ)(e:Electric)(b:Magnetic)(i:Fin 4):ℝ:=
    deriv (fun s:ℝ↦lagColor g (eShift e i s) b) 0
theorem actual_momentum{g:ℝ}(hg:g≠0)(e:Electric)(b:Magnetic)(i:Fin 4):
    momentum g e b i=e i/g^2:=by
  unfold momentum
  simp_rw [lag_color,actual_eShift]
  have H:=(((((hasDerivAt_id' (0:ℝ)).const_mul (2*e i)).const_add (eSq e)).add
    ((hasDerivAt_id' (0:ℝ)).pow 2)).sub_const (bSq b)).div_const (2*g^2)
  apply H.congr_deriv (by simp;field_simp [hg]) |>.deriv
def energyColor(g:ℝ)(e:Electric)(b:Magnetic):ℝ:=
  (∑i,momentum g e b i*e i)-lagColor g e b
theorem actual_legendre{g:ℝ}(hg:g≠0)(e:Electric)(b:Magnetic):
    energyColor g e b=(eSq e+bSq b)/(2*g^2):=by
  unfold energyColor
  simp_rw [actual_momentum hg,lag_color]
  have E:∑i:Fin 4,e i/g^2*e i=eSq e/g^2:=by
    rw [eSq,sum_div]
    apply sum_congr rfl;intro i _
    ring
  rw [E];ring
def euclideanGram(p q:Fin 6):ℝ:=
  ((1:Matrix (Fin 4) (Fin 4) ℝ).submatrix (pairBasis p) (pairBasis q)).det
theorem gram_actual(p q:Fin 6):euclideanGram p q=if p=q then 1 else 0:=by
  rw [euclideanGram,Matrix.det_fin_two]
  fin_cases p <;>fin_cases q <;>norm_num [pairBasis,Matrix.submatrix_apply,Matrix.one_apply]
def spatialStar(b:Magnetic):Magnetic:=![b 3,-b 4,b 5,b 0,-b 1,b 2]
theorem star_actual(f b:Magnetic):
    wedge4 f (spatialStar b)=∑p:Fin 6,∑q:Fin 6,euclideanGram p q*f p*b q:=by
  simp [wedge4,spatialStar,gram_actual,Fin.sum_univ_succ]
  ring
theorem star_involution(b:Magnetic):spatialStar (spatialStar b)=b:=by
  ext p;fin_cases p <;>simp [spatialStar]
def qColor(b:Magnetic):ℝ:=wedge4 b b/(16*π^2)
theorem actual_topological_color(b:Magnetic):
    qColor b=(∑p:Fin 6,∑q:Fin 6,(pairSign p q:ℝ)*b p*b q)/(16*π^2):=by
  rw [TensorTorus.wedge4_actual,qColor]
def squareGap(s:ℝ)(b:Magnetic):ℝ:=
    (b 0-s*b 3)^2+(b 1+s*b 4)^2+(b 2-s*b 5)^2
theorem complete_positive{g:ℝ}(hg:g≠0)(e:Electric)(b:Magnetic):
    energyColor g e b-(8*π^2/g^2)*qColor b=(eSq e+squareGap 1 b)/(2*g^2):=by
  rw [actual_legendre hg,qColor]
  unfold squareGap wedge4 bSq
  norm_num [Fin.sum_univ_succ]
  field_simp [hg,pi_ne_zero] <;> ring
theorem complete_negative{g:ℝ}(hg:g≠0)(e:Electric)(b:Magnetic):
    energyColor g e b+(8*π^2/g^2)*qColor b=(eSq e+squareGap (-1) b)/(2*g^2):=by
  rw [actual_legendre hg,qColor]
  unfold squareGap wedge4 bSq
  norm_num [Fin.sum_univ_succ]
  field_simp [hg,pi_ne_zero] <;> ring
theorem positive_bound{g:ℝ}(hg:g≠0)(e:Electric)(b:Magnetic):
    (8*π^2/g^2)*qColor b≤energyColor g e b:=by
  apply sub_nonneg.mp;rw [complete_positive hg];unfold eSq squareGap;positivity
theorem negative_bound{g:ℝ}(hg:g≠0)(e:Electric)(b:Magnetic):
    -(8*π^2/g^2)*qColor b≤energyColor g e b:=by
  apply sub_nonneg.mp
  rw [neg_mul,sub_neg_eq_add,complete_negative hg];unfold eSq squareGap;positivity
theorem saturation{g:ℝ}(hg:g≠0)(b:Magnetic)(hs:spatialStar b=b):
    energyColor g (fun _↦0) b=(8*π^2/g^2)*qColor b:=by
  have H0:=congrFun hs 0;have H1:=congrFun hs 1;have H2:=congrFun hs 2
  simp [spatialStar] at H0 H1 H2
  apply sub_eq_zero.mp
  rw [complete_positive hg]
  unfold eSq squareGap
  simp [←H0,←H1,←H2]
#print axioms actual_legendre
#print axioms star_actual
#print axioms complete_positive
#print axioms complete_negative
#print axioms saturation
end AdS5CFT4.Localization.FiveInstanton
