import AdS5CFT4.Moduli.TenS5ChiralMixedGaugeCurrent
noncomputable section
namespace AdS5CFT4.Moduli.ChiralUniversalMixedHodge
open AdS5CFT4.Moduli.ChiralMixedGaugeCurrent.F5 (stress actual_stress)
abbrev E5:=Fin 5
abbrev Two:=E5→E5→ℝ
abbrev Three:=E5→E5→E5→ℝ
/-- Actual oriented Euclidean tangent-frame fiveform sign. -/
def ep(a b c d e:E5):ℝ:=if a=b∨a=c∨a=d∨a=e∨b=c∨b=d∨b=e∨c=d∨c=e∨d=e then 0 else
 (if b<a then -1 else 1)*(if c<a then -1 else 1)*(if d<a then -1 else 1)*(if e<a then -1 else 1)*
 (if c<b then -1 else 1)*(if d<b then -1 else 1)*(if e<b then -1 else 1)*(if d<c then -1 else 1)*(if e<c then -1 else 1)*(if e<d then -1 else 1)
def ps:List (E5×E5):=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def star2(U:Two)(a b c:E5):ℝ:=(ps.map fun p=>ep p.1 p.2 a b c*U p.1 p.2).sum
def wedge4(A B:Two)(a b c d:E5):ℝ:=A a b*B c d-A a c*B b d+A a d*B b c+A b c*B a d-A b d*B a c+A c d*B a b
def star4wedge(A B:Two)(m:E5):ℝ:=if m=0 then wedge4 A B 1 2 3 4 else if m=1 then -wedge4 A B 0 2 3 4 else if m=2 then wedge4 A B 0 1 3 4 else if m=3 then -wedge4 A B 0 1 2 4 else wedge4 A B 0 1 2 3
def contractStar(A B:Two)(m:E5):ℝ:=(ps.map fun p=>star2 A m p.1 p.2*B p.1 p.2).sum
lemma actual_star_wedge(A B:Two)(m:E5):star4wedge A B m=contractStar A B m:=by
 fin_cases m <;>norm_num [star4wedge,wedge4,contractStar,star2,ps,ep] <;>ring
/-- Ω_A=α−iβ, r=ι_yα, b=ι_yβ (physical C2=r,B=b),
second chiral derivative dr,db. In oriented unit tangent frame
*5 r=β_T and *5 b=−α_T from +i ambient chirality and outward normal.
Physical F5 symmetric CS=(B∧F−C∧H)/2. -/
def CS(r b dr db:Two)(m:E5):ℝ:=(star4wedge b dr m-star4wedge r db m)/2
def pair3(α β:Three)(dr db:Two)(m:E5):ℝ:=(ps.map fun p=>α m p.1 p.2*dr p.1 p.2+β m p.1 p.2*db p.1 p.2).sum
lemma actual_CS(r b dr db:Two)(α β:Three)(m:E5)
 (hα:∀a i j,star2 b a i j= -α a i j)(hβ:∀a i j,star2 r a i j=β a i j):
 CS r b dr db m= -pair3 α β dr db m/2:=by
 unfold CS pair3;rw [actual_star_wedge,actual_star_wedge];unfold contractStar
 simp_rw [hα,hβ];norm_num [ps] <;>ring
/-- Original G3 raw contraction factor (1/4)*3*2! in mixed stress;
RR cross diagonal background supports give 2k (earlier exact F5
actual_stress), using standard oriented orthonormal frame isometry. -/
def totalStress(r b dr db:Two)(α β:Three)(m:E5):ℝ:=3/2*pair3 α β dr db m+stress (CS r b dr db m)
theorem actual_totalStress(r b dr db:Two)(α β:Three)(m:E5)
 (hα:∀a i j,star2 b a i j= -α a i j)(hβ:∀a i j,star2 r a i j=β a i j):
 totalStress r b dr db α β m=pair3 α β dr db m/2:=by
 unfold totalStress;rw [actual_CS r b dr db α β m hα hβ,actual_stress];ring
#print axioms actual_star_wedge
#print axioms actual_CS
#print axioms actual_totalStress
end AdS5CFT4.Moduli.ChiralUniversalMixedHodge
