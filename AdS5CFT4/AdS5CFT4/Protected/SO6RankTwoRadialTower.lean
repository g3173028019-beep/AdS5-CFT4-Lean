import AdS5CFT4.Protected.SO6RadialRankTwoRead
import AdS5CFT4.Protected.SO6RectangularENorm
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Finset MvPolynomial
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate BigOperators

def radialLap(F:R3):R3:=∑e:Fin 6×Fin 3,pderiv e (pderiv e F)
lemma lap_D(F:R3):radialLap F=∑s:Fin 6,D s s F:=by unfold radialLap;rw [Fintype.sum_prod_type];rfl
lemma radial_adj(F G:R3):Gaussian.inner (K*F) G=Gaussian.inner F (radialLap G):=by rw [adj_K,←inner_sum_right,lap_D]
lemma lap_subR(F G:R3):radialLap (F-G)=radialLap F-radialLap G:=by simp [radialLap,map_sub,sum_sub_distrib]
lemma lap_scaleR(c:ℂ)(F:R3):radialLap (C c*F)=C c*radialLap F:=by simp [radialLap,pderiv_C_mul,mul_sum]
lemma actual_harm_lap:radialLap harm4=0:=by
 rw [harm4,lap_subR,(map_ofNat (C:ℂ→+*R3) 2).symm,lap_scaleR,lap_D,lap_D,total_D_E,total_D_C]
 norm_num [Fintype.card_fin]
 rw [map_ofNat (C:ℂ→+*R3) 2];ring
lemma pair_degree2(s t:Fin 6):(T s t:R3).IsHomogeneous 2:=by
 unfold T x;apply IsHomogeneous.sum;intro a _;exact (isHomogeneous_X ℂ (s,a)).mul (isHomogeneous_X ℂ (t,a))
lemma K_degree2:(K:R3).IsHomogeneous 2:=by unfold K;apply IsHomogeneous.sum;intro s _;exact pair_degree2 s s
lemma E_degree4:(E4:R3).IsHomogeneous 4:=by
 unfold E4;apply IsHomogeneous.sum;intro s _;apply IsHomogeneous.sum;intro t _;exact (pair_degree2 s t).mul (pair_degree2 s t)
lemma harm_degree4:harm4.IsHomogeneous 4:=by
 unfold harm4 C4
 rw [(map_ofNat (C:ℂ→+*R3) 2).symm]
 exact (E_degree4.C_mul _).sub (K_degree2.mul K_degree2)
theorem actual_harm_norm:Gaussian.inner harm4 harm4=5760:=by
 have A:Gaussian.inner (C4:R3) C4=2880:=by rw [C_norm];norm_num
 have B:Gaussian.inner (E4:R3) E4=2160:=by rw [E_norm];norm_num
 have D:Gaussian.inner (C4:R3) E4=1440:=by rw [CE_gram];norm_num
 have E:Gaussian.inner (E4:R3) C4=1440:=by rw [←inner_conj,D];norm_num <;> simp only [map_ofNat]
 unfold harm4
 rw [(map_ofNat (C:ℂ→+*R3) 2).symm]
 simp only [Perturbative.BargmannTransport.inner_sub_left,Perturbative.BargmannTransport.inner_sub_right,inner_scalarL,inner_scalarR,A,B,D,E]
 rw [map_ofNat (starRingEnd ℂ) 2];norm_num
theorem actual_lap_Kmul(F:R3){t:ℕ}(h:F.IsHomogeneous t):radialLap (K*F)=K*radialLap F+C (36+4*(t:ℂ))*F:=by
 have E(e:Fin 6×Fin 3):pderiv e (pderiv e (K*F))=2*F+4*(X e*pderiv e F)+K*pderiv e (pderiv e F):=by
   rcases e with ⟨s,i⟩
   rw [pderiv_mul]
   simp only [map_add,pderiv_mul,diff_K,x,Derivation.map_natCast,pderiv_X_self,zero_mul,zero_add]
   rw [←map_ofNat (C:ℂ→+*R3) 2,pderiv_C,map_ofNat (C:ℂ→+*R3) 2];ring
 conv_lhs=>rw [radialLap]
 simp_rw [E,sum_add_distrib,←mul_sum]
 rw [h.sum_X_mul_pderiv]
 simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,map_add,map_mul,map_ofNat,map_natCast]
 unfold radialLap;ring

def rtower(k:ℕ)(F:R3):R3:=K^k*F
lemma rtower_succ(k:ℕ)(F:R3):rtower (k+1) F=K*rtower k F:=by unfold rtower;rw [pow_succ];ring
lemma rtower_hom(F:R3){t:ℕ}(h:F.IsHomogeneous t)(k:ℕ):(rtower k F).IsHomogeneous (2*k+t):=by exact (K_degree2.pow k).mul h
def radialCoeff(t k:ℕ):ℂ:=4*((k+1:ℕ):ℂ)*((9+t+k:ℕ):ℂ)
theorem actual_rtower_lower(F:R3){t:ℕ}(h:F.IsHomogeneous t)(L:radialLap F=0)(k:ℕ):
 radialLap (rtower (k+1) F)=C (radialCoeff t k)*rtower k F:=by
 induction k with
 |zero=>rw [rtower_succ];simp only [rtower,pow_zero,one_mul];rw [actual_lap_Kmul F h,L,mul_zero,zero_add,show radialCoeff t 0=36+4*(t:ℂ) by unfold radialCoeff;push_cast;ring]
 |succ k ih=>
   rw [rtower_succ,actual_lap_Kmul _ (rtower_hom F h (k+1)),ih]
   rw [show K*(C (radialCoeff t k)*rtower k F)=C (radialCoeff t k)*rtower (k+1) F by rw [rtower_succ];ring]
   rw [←add_mul,←map_add,show radialCoeff t k+(36+4*((2*(k+1)+t:ℕ):ℂ))=radialCoeff t (k+1) by unfold radialCoeff;push_cast;ring]
def radialWeight(t k:ℕ):ℂ:=∏i∈range k,radialCoeff t i
theorem actual_rtower_norm(F:R3){t:ℕ}(h:F.IsHomogeneous t)(L:radialLap F=0)(k:ℕ):Gaussian.inner (rtower k F) (rtower k F)=radialWeight t k*Gaussian.inner F F:=by
 induction k with
 |zero=>simp [rtower,radialWeight]
 |succ k ih=>
   conv_lhs=>arg 1;rw [rtower_succ]
   rw [radial_adj,actual_rtower_lower F h L,inner_scalarR,ih]
   simp only [radialWeight,prod_range_succ];ring
theorem actual_radial_harm_orth(m:ℕ):Gaussian.inner (rtower (m+2) (1:R3)) (rtower m harm4)=0:=by
 induction m with
 |zero=>change Gaussian.inner (rtower 2 (1:R3)) (rtower 0 harm4)=0; rw [rtower_succ 1,radial_adj,show rtower 0 harm4=harm4 by simp[rtower],actual_harm_lap]; unfold Gaussian.inner; simp
 |succ m ih=>
   conv_lhs=>arg 1;rw [rtower_succ]
   rw [radial_adj,actual_rtower_lower _ harm_degree4 actual_harm_lap,inner_scalarR,ih,mul_zero]
#print axioms actual_harm_lap
#print axioms actual_harm_norm
#print axioms actual_rtower_lower
#print axioms actual_rtower_norm
#print axioms actual_radial_harm_orth
end AdS5CFT4.Protected.RectangularGram
