import AdS5CFT4.Moduli.TenS5ChiralUniversalMixedHodge
noncomputable section
namespace AdS5CFT4.Moduli.GaugeMixedCSStress
open Finset ChiralUniversalMixedHodge
open scoped BigOperators
def fslot(p:Bool):Finset E5:=if p then {1,2} else {3,4}
def eslot(p:Bool):Finset E5:=univ\fslot p
def extShuffle(S T:Finset E5):ℤ:=(-1)^((S.product T).filter fun p=>p.2<p.1).card
def extStar(S:Finset E5):ℤ:=extShuffle S (univ\S)*(if 0∈S then -1 else 1)
lemma actual_ext_stars(p:Bool):extStar (fslot p)=1∧extStar (eslot p)= -1:=by cases p <;>decide
def eSign(p:Bool):ℤ:= -extStar (fslot p)
def mSign(p:Bool):ℤ:=eSign p*extStar (eslot p)
lemma actual_selfdual_signs(p:Bool):eSign p= -1∧mSign p=1:=by
 obtain ⟨A,B⟩:=actual_ext_stars p;simp [eSign,mSign,A,B]
/-- F5 electric(3,2)−magnetic(2,3) only: after contraction with μ=0
and one internal index, both supports have ext2/int2; opposite
ordering has ext1/int3 vs ext3/int1 and gives zero. Standard product
Hodge sign is positive here; magnetic contraction crosses two external
legs. Actual exterior insertion 0 and Lorentz norm tracked below. -/
def extWeight(p q:Bool):ℤ:=if (0:E5)∈eslot p∧(eslot p).erase 0=fslot q then
 eSign p*mSign q*(-1)^((eslot p).filter fun i=>i<0).card*
 (if (0:E5)∈(eslot p).erase 0 then -1 else 1) else 0
lemma actual_overlap(p q:Bool):extWeight p q=if p=q then 0 else -1:=by cases p <;>cases q <;>decide
def mode(A B:Two)(p:Bool):Two:=if p then A else B
/-- Actual Einstein F5 source contraction 4!/96=1/4; independent
internal tangent 2-form coefficients use the prior Euclidean5
signed star component kernel (no guessed isotropic stress). -/
def rawStress(k:ℝ)(A B:Two)(m:E5):ℝ:=k^2/4*(∑p:Bool,∑q:Bool,(extWeight p q:ℝ)*contractStar (mode A B q) (mode A B p) m)
lemma actual_wedge_comm(A B:Two)(m:E5):star4wedge A B m=star4wedge B A m:=by
 fin_cases m <;>norm_num [star4wedge,wedge4] <;>ring
theorem actual_cross_stress(k:ℝ)(A B:Two)(m:E5):rawStress k A B m= -k^2/2*star4wedge A B m:=by
 unfold rawStress
 simp [Fintype.sum_bool,actual_overlap,mode]
 rw [←actual_star_wedge,←actual_star_wedge,actual_wedge_comm B A m]
 ring
#print axioms actual_ext_stars
#print axioms actual_selfdual_signs
#print axioms actual_overlap
#print axioms actual_cross_stress
end AdS5CFT4.Moduli.GaugeMixedCSStress
