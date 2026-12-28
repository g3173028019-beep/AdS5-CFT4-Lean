import AdS5CFT4.SUSY.QuarterBPS
import AdS5CFT4.SUSY.IndexSupercharge

/-! Adjacent holomorphic three-scalar highest weights of type
[a,b,c] can saturate Δ=3a/2+b+c/2 through the two radial roots
of the highest first R spinor. The common projective identity
must act by zero. Compare the genuine one-sixteenth-BPS
Hamiltonian with spacetime spin already derived in IndexQ. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.BPS
open SharedGrading

def eighth (i:Fin 2):Roots:=(1,i,0)
def tripleCharge:SMat:=(3/2:ℂ) • h0+h1+(1/2:ℂ) • h2

theorem center_sum:
 (∑i:Fin 2,diagEntry (tP i))+(∑i:Fin 2,diagEntry (tM i))+
 (∑i:Fin 2,diagEntry (fP i))+(∑i:Fin 2,diagEntry (fM i))=(1:SMat):=by
 ext i j
 rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> fin_cases i <;>fin_cases j <;>
   norm_num [diagEntry,tP,tM,fP,fM,Fin.sum_univ_two,Matrix.single,Matrix.one_apply]

theorem two_pair_sum:
 (∑i:Fin 2,ac (eighth i))=energy-(tripleCharge+(1/2:ℂ) • (1:SMat)):=by
 rw [←center_sum]
 simp only [Fin.sum_univ_two,ac_formula,eighth,ts,fs,sg,energy,tripleCharge,h0,h1,h2]
 norm_num [smul_add,smul_sub,smul_smul]
 module

theorem physical_triple_charge:tripleCharge=AdS5CFT4.SUSY.IndexQ.totalR:=by
 ext i j
 rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> fin_cases i <;>fin_cases j <;>
 norm_num [tripleCharge,h0,h1,h2,AdS5CFT4.SUSY.IndexQ.totalR,AdS5CFT4.SUSY.IndexQ.rot,
    AdS5CFT4.SUSY.IndexQ.spinW,evenM,tP,tM,fP,fM,diagEntry,Matrix.diagonal_apply,
    Matrix.single,Fin.sum_univ_two,Fin.sum_univ_three,smul_eq_mul]

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable (R:RadialRepresentation V)

lemma triple_weight{v:V}{a b c:ℕ}(h:Labels R v a b c):
 R.op tripleCharge v=(↑((3*(a:ℝ)+2*b+c)/2):ℂ) • v:=by
 rw [tripleCharge,map_add,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.add_apply,
  LinearMap.smul_apply,LinearMap.smul_apply,h.1,h.2.1,h.2.2]
 push_cast
 module

theorem eighth_shortening(hcenter:R.op (1:SMat)=0){v:V}(hv:v≠0){a b c:ℕ}{Δ:ℝ}
 (h:Labels R v a b c)(hE:R.op energy v=(Δ:ℂ) • v):
 (3*(a:ℝ)+2*b+c)/2≤Δ ∧
 (Δ=(3*(a:ℝ)+2*b+c)/2↔∀i:Fin 2,R.op (raising (eighth i)) v=0∧R.op (partner (eighth i)) v=0):=by
 have J:R.op (tripleCharge+(1/2:ℂ) • (1:SMat)) v=
    (↑((3*(a:ℝ)+2*b+c)/2):ℂ) • v:=by
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hcenter,LinearMap.zero_apply,smul_zero,add_zero,triple_weight R h]
 have M:∑i:Fin 2,ac (eighth i)=(1:ℂ) • (energy-(tripleCharge+(1/2:ℂ) • (1:SMat))):=by
   simpa using two_pair_sum
 exact ⟨family_bound R eighth _ (s:=1) (by norm_num) M hv hE J,
  family_short R eighth _ (s:=1) (by norm_num) M hv hE J⟩

theorem selected_label{v:V}(hv:v≠0)(hc:R.op (1:SMat)=0)
 (h:Labels R v 4 0 0)(hE:R.op energy v=(6:ℂ) • v):
 ∀i:Fin 2,R.op (raising (eighth i)) v=0∧R.op (partner (eighth i)) v=0:=by
 have E:=eighth_shortening R hc hv h (Δ:=6) hE
 apply E.2.mp
 norm_num

#print axioms two_pair_sum
#print axioms physical_triple_charge
#print axioms eighth_shortening
#print axioms selected_label
end AdS5CFT4.SUSY.Super.BPS
