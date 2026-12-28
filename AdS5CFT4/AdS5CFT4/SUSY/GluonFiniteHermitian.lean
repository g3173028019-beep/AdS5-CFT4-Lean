import AdS5CFT4.SUSY.GluonFiniteColor
import AdS5CFT4.SUSY.GluonCollinearGram
import AdS5CFT4.SUSY.FiniteColorWeightedBargmann
/-! Actual weighted positive physical Gram for the selected
finite-color F^+ jets. The non-symmetric divided-jet density
is symmetric only with the independent singleton weights 1,3,6.
The normal-ordered matrix-coordinate vertex intertwines into
the measured unit Bargmann pairing; no trace-label Gram. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.GluonCollinear
open SL2Finite
open FiniteColorWeighted (rescale rescaleV rescale_smul gGram gram_pos)
open AdS5CFT4.Protected.Gaussian (inner)
open AdS5CFT4.Perturbative.BargmannTransport
set_option backward.isDefEq.respectTransparency false
def sf(a:Fin 3):ℂ:=(Real.sqrt (weight a.val):ℂ)
lemma sf_ne(a:Fin 3):sf a≠0:=by
 have E:0<weight a.val:=by unfold weight;positivity
 unfold sf
 exact_mod_cast (Real.sqrt_pos.2 E).ne'
lemma sf_sq(a:Fin 3):sf a*sf a=if a=0 then 1 else if a=1 then 3 else 6:=by
 have E:(Real.sqrt (weight a.val):ℂ)*(Real.sqrt (weight a.val):ℂ)=(weight a.val:ℂ):=by
   exact_mod_cast Real.mul_self_sqrt (show 0≤weight a.val by unfold weight;positivity)
 unfold sf
 rw [E]
 fin_cases a<;>norm_num [weight]
def normalizedSpin(a b c d:Fin 3):ℂ:=density a b c d*sf a*sf b/(sf c*sf d)
lemma weighted_spin(a b c d:Fin 3):
 density a b c d*sf a*sf a*sf b*sf b=density c d a b*sf c*sf c*sf d*sf d:=by
 have E(x y:Fin 3)(t:ℂ):
 t*sf x*sf x*sf y*sf y=t*(if x=0 then 1 else if x=1 then 3 else 6)*(if y=0 then 1 else if y=1 then 3 else 6):=by
   rw [show t*sf x*sf x*sf y*sf y=t*(sf x*sf x)*(sf y*sf y) by ring,sf_sq,sf_sq]
 rw [E,E]
 fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases d<;>norm_num [density_read,tableRat]
lemma normalized_sym(a b c d:Fin 3):normalizedSpin a b c d=normalizedSpin c d a b:=by
 unfold normalizedSpin
 apply (div_eq_div_iff (mul_ne_zero (sf_ne _) (sf_ne _)) (mul_ne_zero (sf_ne _) (sf_ne _))).2
 have H:=weighted_spin a b c d
 linear_combination H
lemma normalized_real(a b c d:Fin 3):starRingEnd ℂ (normalizedSpin a b c d)=normalizedSpin a b c d:=by
 have R(x:Fin 3):starRingEnd ℂ (sf x)=sf x:=by simp [sf]
 have S:starRingEnd ℂ (density a b c d)=density a b c d:=by rw [density_read];simp
 simp only [normalizedSpin,map_div₀,map_mul,R,S]
def Hnorm{N:ℕ}(F:Poly 3 N):Poly 3 N:=
 (-(1/(2*(N:ℂ)))) • ∑a:Fin 3×Fin 3,∑c:Fin 3×Fin 3,normalizedSpin a.1 a.2 c.1 c.2 • V a.1 a.2 c.1 c.2 F
theorem Hg_rescale{N:ℕ}(F:Poly 3 N):rescale sf (Hg F)=Hnorm (rescale sf F):=by
 unfold Hg Hnorm
 simp only [map_sum,rescale_smul,rescaleV sf sf_ne,smul_smul,normalizedSpin]
 rw [sum2_read]
 simp_rw [sum2_read (ι:=Fin 3)]
 apply congrArg (fun P:Poly 3 N=>(-(1/(2*(N:ℂ)))) • P)
 apply Finset.sum_congr rfl;intro a _
 apply Finset.sum_congr rfl;intro b _
 apply Finset.sum_congr rfl;intro c _
 apply Finset.sum_congr rfl;intro d _
 congr 1;ring
set_option backward.isDefEq.respectTransparency true in
theorem Hnorm_adj{N:ℕ}(F G:Poly 3 N):inner (Hnorm F) G=inner F (Hnorm G):=by
 rw [Hnorm,Hnorm,bra_smul,ket_smul]
 have C0:(starRingEnd ℂ) (-(1/(2*(N:ℂ))))= -(1/(2*(N:ℂ))):=by simp [map_ofNat]
 rw [C0]
 apply congrArg (fun x:ℂ=> (-(1/(2*(N:ℂ))))*x)
 simp_rw [inner_sum_left,inner_sum_right,bra_smul,ket_smul,normalized_real,V_Hermitian]
 rw [Finset.sum_comm]
 simp only [normalized_sym]
theorem true_Hermitian{N:ℕ}(F G:Poly 3 N):gGram sf (Hg F) G=gGram sf F (Hg G):=by
 unfold gGram;rw [Hg_rescale,Hg_rescale];exact Hnorm_adj _ _
theorem true_positive{N:ℕ}(F:Poly 3 N)(h:F≠0):0<(gGram sf F F).re:=gram_pos sf sf_ne F h
theorem actual_eigen_real{N:ℕ}(F:Poly 3 N)(h:F≠0)(x:ℂ)(E:Hg F=x • F):x.im=0:=by
 have H:=true_Hermitian F F
 rw [E] at H
 simp only [gGram,rescale_smul,bra_smul,ket_smul] at H
 have N0:inner (rescale sf F) (rescale sf F)≠0:=by
    intro Z
    have G:=true_positive F h
    change 0<(inner (rescale sf F) (rescale sf F)).re at G
    rw [Z] at G;norm_num at G
 have Q:(starRingEnd ℂ) x=x:=mul_right_cancel₀ N0 H
 have L:=congrArg Complex.im Q
 change -x.im=x.im at L
 linarith
#print axioms weighted_spin
#print axioms true_Hermitian
#print axioms true_positive
#print axioms actual_eigen_real
end AdS5CFT4.SUSY.GluonCollinear
