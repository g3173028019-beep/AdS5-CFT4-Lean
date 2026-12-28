import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShearProca
open Real Finset
open scoped BigOperators
abbrev V4:=Fin 4→ℝ
def pvec(x y z:ℝ):Fin 3→ℝ:=![x,y,z]
def en(x y z:ℝ):ℝ:=(1+x^2+y^2+z^2)/2
def mu(x y z:ℝ):ℝ:=(1-x^2-y^2-z^2)/2
def delta(i j:Fin 3):ℝ:=if i=j then 1 else 0
def direction(b:Bool):ℝ:=if b then 1 else -1
def metric(i:Fin 4):ℝ:=if i=0 then -1 else 1
def mdot(a b:V4):ℝ:=∑i,metric i*a i*b i
def momentum(b:Bool)(x y z:ℝ):V4:=![-en x y z,direction b*x,direction b*y,direction b*z]
/-- Covariant polarization multiplied by the dimensionless mass μ. -/
def scaledPol(b:Bool)(x y z:ℝ)(i:Fin 3):V4:=
 ![-direction b*pvec x y z i,
   mu x y z*delta 0 i+x*pvec x y z i,
   mu x y z*delta 1 i+y*pvec x y z i,
   mu x y z*delta 2 i+z*pvec x y z i]
lemma mass_shell(x y z:ℝ):mdot (momentum true x y z) (momentum true x y z)=-(mu x y z)^2:=by
 simp [mdot,momentum,metric,direction,en,mu,Fin.sum_univ_four] <;>ring
theorem actual_transverse(b:Bool)(x y z:ℝ)(i:Fin 3):mdot (momentum b x y z) (scaledPol b x y z i)=0:=by
 cases b <;> fin_cases i <;>
  simp [mdot,momentum,metric,direction,scaledPol,pvec,delta,en,mu,Fin.sum_univ_four] <;>ring
theorem actual_pol_Gram(b:Bool)(x y z:ℝ)(i j:Fin 3):
 mdot (scaledPol b x y z i) (scaledPol b x y z j)=(mu x y z)^2*delta i j:=by
 cases b <;> fin_cases i <;> fin_cases j <;>
  simp [mdot,metric,direction,scaledPol,pvec,delta,mu,Fin.sum_univ_four] <;>ring
def fs(k a:V4)(i j:Fin 4):ℝ:=k i*a j-k j*a i
/-- Literal T_xy of the complex massive Proca field at zero total
spatial momentum. Offdiagonal metric trace terms vanish. The two i
factors in the field strengths give the minus sign. -/
def source(k l a b:V4)(m:ℝ):ℝ:=
 -(∑i:Fin 4,metric i*(fs k a 1 i*fs l b 2 i+fs k a 2 i*fs l b 1 i))+
 m^2*(a 1*b 2+a 2*b 1)
def raw(x y z:ℝ)(i j:Fin 3):ℝ:=source (momentum true x y z) (momentum false x y z)
 (scaledPol true x y z i) (scaledPol false x y z j) (mu x y z)
def simple(x y z:ℝ)(i j:Fin 3):ℝ:=
 2*(en x y z)^2*(delta 0 i*delta 1 j+delta 1 i*delta 0 j)+2*x*y*delta i j-
 2*en x y z*(pvec x y z i*(x*delta 1 j+y*delta 0 j)+pvec x y z j*(x*delta 1 i+y*delta 0 i))+
 4*x*y*pvec x y z i*pvec x y z j
theorem actual_amplitude(x y z:ℝ)(i j:Fin 3):raw x y z i j=(mu x y z)^2*simple x y z i j:=by
 fin_cases i <;> fin_cases j <;>
  simp [raw,source,fs,momentum,scaledPol,metric,direction,simple,pvec,delta,mu,en,Fin.sum_univ_four] <;>ring
lemma actual_simple_sum(x y z:ℝ):∑i:Fin 3,∑j:Fin 3,(simple x y z i j)^2=
 8*(en x y z)^4-8*(en x y z)^2*(x^2+y^2)+12*x^2*y^2:=by
 simp [simple,pvec,delta,en,Fin.sum_univ_three] <;>ring
/-- All 3×3 genuine Proca particle-antiparticle polarizations. -/
def normIntensity(x y z:ℝ):ℝ:=∑i:Fin 3,∑j:Fin 3,(raw x y z i j/(mu x y z)^2)^2
theorem actual_norm_intensity {x y z:ℝ}(mn:mu x y z≠0):normIntensity x y z=
 8*(en x y z)^4-8*(en x y z)^2*(x^2+y^2)+12*x^2*y^2:=by
 unfold normIntensity
 simp_rw [actual_amplitude]
 have E(i j:Fin 3):(mu x y z)^2*simple x y z i j/(mu x y z)^2=simple x y z i j:=by
   field_simp [mn]
 simp_rw [E]
 exact actual_simple_sum x y z
lemma actual_source_scaling(k l a b:V4)(m d c:ℝ):
 source (fun i=>d*k i) (fun i=>d*l i) (fun i=>c*a i) (fun i=>c*b i) (d*m)=d^2*c^2*source k l a b m:=by
 simp [source,fs,Fin.sum_univ_four] <;>ring
def physicalIntensity(E m x y z:ℝ):ℝ:=(E+m)^4*normIntensity (x/(E+m)) (y/(E+m)) (z/(E+m))
lemma physical_en {E m x y z:ℝ}(dn:E+m≠0)(shell:E^2=m^2+x^2+y^2+z^2):
 (E+m)*en (x/(E+m)) (y/(E+m)) (z/(E+m))=E:=by
 unfold en
 field_simp [dn]
 linear_combination -shell
lemma physical_mu {E m x y z:ℝ}(dn:E+m≠0)(shell:E^2=m^2+x^2+y^2+z^2):
 (E+m)*mu (x/(E+m)) (y/(E+m)) (z/(E+m))=m:=by
 unfold mu
 field_simp [dn]
 linear_combination shell
theorem actual_physical_intensity {E m x y z:ℝ}(ep:0<E)(mp:0<m)(shell:E^2=m^2+x^2+y^2+z^2):
 physicalIntensity E m x y z=8*E^4-8*E^2*(x^2+y^2)+12*x^2*y^2:=by
 have D:0<E+m:=add_pos ep mp
 have A:=physical_en D.ne' shell
 have B:=physical_mu D.ne' shell
 have C:mu (x/(E+m)) (y/(E+m)) (z/(E+m))≠0:=by
   intro h;rw [h,mul_zero] at B;linarith
 unfold physicalIntensity
 rw [actual_norm_intensity C]
 have X:en (x/(E+m)) (y/(E+m)) (z/(E+m))=E/(E+m):=by
   apply (eq_div_iff D.ne').2
   linarith [A]
 rw [X]
 field_simp [D.ne'] <;>ring
#print axioms actual_transverse
#print axioms actual_pol_Gram
#print axioms actual_amplitude
#print axioms actual_source_scaling
#print axioms actual_physical_intensity
end AdS5CFT4.Moduli.CoulombShearProca
