import AdS5CFT4.SUSY.MarginalDescendantChart
/-! Actual Euclidean scalar state-operator inversion of the
literal separated two- and three-point distances. No abstract
descendant coefficient is assumed. At the regular inverted
origin the conformal quadratic kernel is smooth. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real Finset
open scoped BigOperators

def invPoint(w:Point):Point:=fun i=>w i/dotSq w
def distSq(w x:Point):ℝ:=dotSq (fun i=>w i-x i)
def crossQuad(w x:Point):ℝ:=quad 1 (dotSq x) x w
lemma dotSq_nonneg(w:Point):0≤dotSq w:=sum_nonneg (fun _ _=>sq_nonneg _)

theorem actual_inv_dotSq(w:Point)(H:0<dotSq w):
 dotSq (invPoint w)=(dotSq w)⁻¹:=by
 unfold invPoint dotSq
 simp_rw [div_pow,div_eq_mul_inv]
 rw [←sum_mul]
 have N:(∑ i:Fin 4,w i^2)≠0:=H.ne'
 field_simp [N]

theorem actual_inv_distance(w x:Point)(H:0<dotSq w):
 distSq (invPoint w) x=crossQuad w x/dotSq w:=by
 let S:=dotSq w
 have hS:S≠0:=H.ne'
 unfold distSq invPoint crossQuad quad dotSq
 change (∑i:Fin 4,(w i/S-x i)^2)=
     (1+∑i:Fin 4,(dotSq x*(w i)^2-2*x i*w i))/S
 have L:(∑i:Fin 4,(w i/S-x i)^2)=
     ∑i:Fin 4,((w i)^2/S^2-2*x i*w i/S+(x i)^2):=by
   apply sum_congr rfl;intro i _;ring
 rw [L,sum_add_distrib,sum_sub_distrib,←sum_div,←sum_div,sum_sub_distrib,←mul_sum]
 change S/S^2-(∑i:Fin 4,2*x i*w i)/S+dotSq x=
    (1+(dotSq x*S-(∑i:Fin 4,2*x i*w i)))/S
 field_simp [hS] <;>ring
theorem actual_inv_twoPoint(Δ:ℝ)(w v:Point)(hw:0<dotSq w)(hq:0<crossQuad w v):
 (dotSq w)^(-Δ)*distSq (invPoint w) v^(-Δ)=(crossQuad w v)^(-Δ):=by
 rw [actual_inv_distance w v hw,div_rpow hq.le hw.le]
 field_simp [(rpow_pos_of_pos hw _).ne']

def threeHalfA(Δa Δb:ℝ):ℝ:=(Δb+4-Δa)/2
def threeHalfB(Δa Δb:ℝ):ℝ:=(Δb+Δa-4)/2
def threeHalfC(Δa Δb:ℝ):ℝ:=(Δa+4-Δb)/2
def sepThree(Δa Δb C:ℝ)(y x:Point):ℝ:=
 C*distSq y x^(-threeHalfA Δa Δb)*dotSq y^(-threeHalfB Δa Δb)*dotSq x^(-threeHalfC Δa Δb)

theorem actual_inv_threePoint(Δa Δb C:ℝ)(w x:Point)(hw:0<dotSq w)
    (hx:dotSq x=1)(hq:0<crossQuad w x):
 (dotSq w)^(-Δb)*sepThree Δa Δb C (invPoint w) x=
 C*crossQuad w x^(-threeHalfA Δa Δb):=by
 unfold sepThree
 rw [actual_inv_distance w x hw,actual_inv_dotSq w hw,hx,one_rpow,mul_one,
     div_rpow hq.le hw.le,inv_rpow hw.le]
 have E: -Δb= -threeHalfA Δa Δb + -threeHalfB Δa Δb:=by
   unfold threeHalfA threeHalfB;ring
 rw [E,rpow_add hw]
 field_simp [(rpow_pos_of_pos hw _).ne'] <;>ring

theorem cross_quad_symm(w v:Point):crossQuad w v=crossQuad v w:=by
 unfold crossQuad quad
 simp_rw [sum_sub_distrib,←mul_sum]
 have H:(∑i:Fin 4,2*v i*w i)=(∑i:Fin 4,2*w i*v i):=sum_congr rfl (fun i _=>by ring)
 rw [H]
 unfold dotSq
 ring

#print axioms actual_inv_dotSq
#print axioms actual_inv_distance
#print axioms actual_inv_twoPoint
#print axioms actual_inv_threePoint
end AdS5CFT4.SUSY.MarginalDescendant
