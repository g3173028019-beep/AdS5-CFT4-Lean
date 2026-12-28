import AdS5CFT4.Moduli.TenS5ChiralStaticHodge
noncomputable section
namespace AdS5CFT4.Moduli.ChiralZeroJetHodge
open Finset ChiralUniversalMixedHodge ChiralStaticHodge
open scoped BigOperators
def rho2(s:E5→ℝ)(R:Two)(i j:E5):ℝ:=(s i+s j)*R i j
def rho3(s:E5→ℝ)(C:Three)(i j k:E5):ℝ:=(s i+s j+s k)*C i j k
def tr5(s:E5→ℝ):ℝ:=∑i:E5,s i
lemma epsilon_weight(s:E5→ℝ)(A:Two)(a b i j k:E5):
 ep a b i j k*((s a+s b)*A a b)=(tr5 s-s i-s j-s k)*(ep a b i j k*A a b):=by
 by_cases H:a=b∨a=i∨a=j∨a=k∨b=i∨b=j∨b=k∨i=j∨i=k∨j=k
 · simp [ep,H]
 · push_neg at H
   rcases H with ⟨ab,ai,aj,ak,bi,bj,bk,ij,ik,jk⟩
   have U:({a,b,i,j,k}:Finset E5)=univ:=by
     apply Finset.eq_univ_of_card
     simp [ab,ai,aj,ak,bi,bj,bk,ij,ik,jk]
   have S:tr5 s=s a+s b+s i+s j+s k:=by
     unfold tr5;rw [←U];simp [ab,ai,aj,ak,bi,bj,bk,ij,ik,jk];ring
   rw [S];ring
/-- Actual ascending Hodge complement weights. In general real symmetric
S_t choose an oriented orthonormal eigenframe (spectral theorem and
orthogonal covariance of star/three-form slot action are inputs). -/
theorem actual_star_rho(s:E5→ℝ)(R:Two)(i j k:E5):
 star2 (rho2 s R) i j k=(tr5 s)*star2 R i j k-rho3 s (star2 R) i j k:=by
 unfold star2 rho2 rho3
 simp_rw [epsilon_weight s R]
 norm_num [ps] <;>ring
/-- E normalized C2 acceleration at selected DT=0,T''≠0 event.
For z=a n, q=n·S n, v=S n−qn, s eigenvalues of P S P. Actual
BHS second-jet gives ι_v αtan−q Rα−ρ₂(s)Rα. -/
def accel(s v:E5→ℝ)(q:ℝ)(A:Three)(R:Two)(i j:E5):ℝ:=interior v A i j-q*R i j-rho2 s R i j
lemma actual_star_accel(s v:E5→ℝ)(q:ℝ)(A:Three)(R:Two)(i j k:E5):
 star2 (accel s v q A R) i j k=star2 (interior v A) i j k-q*star2 R i j k-star2 (rho2 s R) i j k:=by
 norm_num [star2,ps,accel] <;>ring
/-- True chiral Hodge acceleration; α,β complementary six-dimensional
ambient triple forms. Standard contraction-star identity for
alternating forms gives IA/IB; here its signs are explicit. -/
theorem actual_accel_hodge(s v:E5→ℝ)(q:ℝ)(A B:Three)(Ra Rb:Two)
 (hs:tr5 s= -q)
 (hA:∀i j k,star2 Rb i j k= -A i j k)(hB:∀i j k,star2 Ra i j k=B i j k)
 (IA:∀i j k,star2 (interior v A) i j k= -wedge1 v Rb i j k)
 (IB:∀i j k,star2 (interior v B) i j k=wedge1 v Ra i j k)(i j k:E5):
 star2 (accel s v q A Ra) i j k=rho3 s B i j k-wedge1 v Rb i j k ∧
 -(star2 (accel s v q B Rb) i j k)=rho3 s A i j k-wedge1 v Ra i j k:=by
 constructor
 · rw [actual_star_accel,actual_star_rho,hs,IA,hB]
   unfold rho3;simp_rw [hB];ring
 · rw [actual_star_accel,actual_star_rho,hs,IB,hA]
   unfold rho3;simp_rw [hA];ring
#print axioms epsilon_weight
#print axioms actual_star_rho
#print axioms actual_star_accel
#print axioms actual_accel_hodge
end AdS5CFT4.Moduli.ChiralZeroJetHodge
