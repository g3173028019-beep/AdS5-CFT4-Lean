import AdS5CFT4.Protected.StringMassiveSpinTwoProjector
import AdS5CFT4.Perturbative.SphereT8PhysicalKinematics
import AdS5CFT4.Protected.StringPoleFullPhysical

/-! Selected two equal-polarization massless NS legs on each chiral
side of a first massive closed-string pole. The independent
literal t8F^4 result is reproduced by the 44-state orthogonal
spin-two projector acting on the actual disk cubic sources.
The 84 three-form vertex is zero at these same-polarization
vertices; the product of left and right sewings gives the selected
closed NSNS pole. Physical disk vertex C.1/C.2 normalization
(Bianchi–Guerrieri 1505.05854), open/closed chiral factorization and
overall string coupling are inputs, not derived here. -/
noncomputable section
namespace AdS5CFT4.Protected.MassiveSew
open AdS5CFT4.Perturbative.ReggeT8
open AdS5CFT4.Perturbative.Sphere
open AdS5CFT4.Protected.StringPole
open Real Filter Set
open scoped Topology

def u0:Sp:=![1,0,0,0,0,0,0,0,0]
def v0(b s:ℝ):Sp:=![angleC b s,angleS b s,0,0,0,0,0,0,0]
def eL:Sp:=![0,0,1,0,0,0,0,0,0]
def eR:Sp:=![0,0,0,1,0,0,0,0,0]

lemma u_unit:MassiveSew.prod u0 u0=1:=by norm_num [MassiveSew.prod,u0,Fin.sum_univ_succ]
lemma left_unit:MassiveSew.prod eL eL=1:=by norm_num [MassiveSew.prod,eL,Fin.sum_univ_succ]
lemma right_unit:MassiveSew.prod eR eR=1:=by norm_num [MassiveSew.prod,eR,Fin.sum_univ_succ]
lemma u_v(b s:ℝ):MassiveSew.prod u0 (v0 b s)=angleC b s:=by norm_num [MassiveSew.prod,u0,v0,Fin.sum_univ_succ]
lemma orthogonal_L(b s:ℝ):MassiveSew.prod u0 eL=0 ∧ MassiveSew.prod (v0 b s) eL=0:=by
 norm_num [MassiveSew.prod,u0,v0,eL,Fin.sum_univ_succ]
lemma orthogonal_R(b s:ℝ):MassiveSew.prod u0 eR=0 ∧ MassiveSew.prod (v0 b s) eR=0:=by
 norm_num [MassiveSew.prod,u0,v0,eR,Fin.sum_univ_succ]
lemma v_unit {b s:ℝ}(B:0<b)(H:b<s):MassiveSew.prod (v0 b s) (v0 b s)=1:=by
 have S:0<s:=B.trans H
 norm_num [MassiveSew.prod,v0,Fin.sum_univ_succ,angleS]
 have Y:0≤1-angleC b s^2:=by
  have L:0≤b/s:=(div_nonneg B.le S.le)
  have R:b/s≤1:=(div_le_one S).mpr H.le
  unfold angleC
  rw [show (1:ℝ)-(1-2*b/s)^2=4*(b/s)*(1-b/s) by ring]
  exact mul_nonneg (mul_nonneg (by norm_num) L) (sub_nonneg.mpr R)
 rw [←pow_two (sqrt _),Real.sq_sqrt Y]
 ring

lemma energyFourth{s:ℝ}(S:0<s):(energy s)^4=s^2/16:=by
 unfold energy
 rw [div_pow,show (sqrt s)^4=((sqrt s)^2)^2 by ring,sq_sqrt S.le]
 ring

def leftSew(b s:ℝ):ℝ:=actualSpinTwoSew (energy s) u0 (v0 b s) eL
def rightSew(b s:ℝ):ℝ:=actualSpinTwoSew (energy s) u0 (v0 b s) eR

lemma left_formula {b s:ℝ}(B:0<b)(H:b<s):leftSew b s=s^2/16*((angleC b s)^2+3):=by
 rw [leftSew,selected_two_vertex _ _ _ _ u_unit (v_unit B H) left_unit (orthogonal_L b s).1 (orthogonal_L b s).2,u_v,energyFourth (B.trans H)]
lemma right_formula {b s:ℝ}(B:0<b)(H:b<s):rightSew b s=s^2/16*((angleC b s)^2+3):=by
 rw [rightSew,selected_two_vertex _ _ _ _ u_unit (v_unit B H) right_unit (orthogonal_R b s).1 (orthogonal_R b s).2,u_v,energyFourth (B.trans H)]

theorem actual_left_vertex_sum{b s:ℝ}(B:0<b)(H:b<s):
 t8Left b s=16*leftSew b s:=by
 rw [t8Left_actual B H,left_formula B H,angleC]
 field_simp [(B.trans H).ne'];ring
theorem actual_right_vertex_sum{b s:ℝ}(B:0<b)(H:b<s):
 t8Right b s=16*rightSew b s:=by
 rw [t8Right_actual B H,right_formula B H,angleC]
 field_simp [(B.trans H).ne'];ring

theorem actual_closed_polarization_sum{b s:ℝ}(B:0<b)(H:b<s):
 NSNSFactor b s=256*leftSew b s*rightSew b s:=by
 rw [NSNSFactor,actual_left_vertex_sum B H,actual_right_vertex_sum B H]
 ring

/-- Analytic polynomial fixed by the actual independent on-shell
four-field t8 contraction on the physical real strip. -/
def kinematicPoly(b s:ℂ):ℂ:=4*(s^2+b^2+(s-b)^2)^2
lemma physical_kinematic{b s:ℝ}(B:0<b)(H:b<s):
 kinematicPoly b s=(NSNSFactor b s:ℝ):=by rw [kinematicPoly,NSNSFactor_actual B H];push_cast;rfl

def selectedAmplitude(a:ℂ)(b:ℝ):ℂ:=kinematicPoly b (-a)*reducedContinuation a b

theorem true_first_closed_sewing_pole{b:ℝ}(B:0<b)(H:b<1):
 Tendsto (fun w:ℂ=>w*selectedAmplitude (w-1) b) (𝓝[≠] 0)
  (𝓝 ((256*leftSew b 1*rightSew b 1:ℝ):ℂ)):=by
 have P:=massive_pole 0 b B H
 simp [diskPolynomial] at P
 have K:=cont_shift (fun w:ℂ=>kinematicPoly b (-(w-1))) (by unfold kinematicPoly;fun_prop)
 simp at K
 have R:=K.mul P
 simp only [mul_one] at R
 have E:kinematicPoly (b:ℂ) 1=((256*leftSew b 1*rightSew b 1:ℝ):ℂ):=by
  simpa only [Complex.ofReal_one,actual_closed_polarization_sum B H] using physical_kinematic B H
 rw [E] at R
 refine R.congr' (Eventually.of_forall (fun w=>?_))
 unfold selectedAmplitude
 dsimp only
 rw [show -(w-1:ℂ)=1-w by ring]
 ring

#print axioms actual_closed_polarization_sum
#print axioms true_first_closed_sewing_pole
end AdS5CFT4.Protected.MassiveSew
