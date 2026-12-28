import AdS5CFT4.Moduli.CoulombThresholdFrame
noncomputable section
namespace AdS5CFT4.Moduli.CoulombTwoRoot
open Matrix Finset StaticForce CoulombThreshold
open scoped BigOperators Matrix

def rootA:Color 3:=!![0,1,0;1,0,0;0,0,0]
def rootB:Color 3:=!![0,0,0;0,0,1;0,1,0]
lemma rootA_H:rootA.IsHermitian:=by
  unfold Matrix.IsHermitian
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [rootA,Matrix.conjTranspose_apply]
lemma rootB_H:rootB.IsHermitian:=by
  unfold Matrix.IsHermitian
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [rootB,Matrix.conjTranspose_apply]
lemma true_color_norm:frobeniusSq (bracket rootA rootB)=2:=by
  norm_num [frobeniusSq,bracket,rootA,rootB,Matrix.mul_apply,Fin.sum_univ_succ,Complex.normSq_apply]

def field(g x y:ℝ)(u v:RealSix):Scalars 3:=fun I=>((g*x*u I:ℝ):ℂ) • rootA+((g*y*v I:ℝ):ℂ) • rootB
lemma field_H(g x y:ℝ)(u v:RealSix):HermitianScalars (field g x y u v):=by
  intro I
  exact (rootA_H.smul (by simp [IsSelfAdjoint])).add (rootB_H.smul (by simp [IsSelfAdjoint]))
def wedge(u v:RealSix)(I J:Fin 6):ℝ:=u I*v J-v I*u J
lemma actual_bracket(g x y:ℝ)(u v:RealSix)(I J:Fin 6):
  bracket (field g x y u v I) (field g x y u v J)=
    ((g^2*x*y*wedge u v I J:ℝ):ℂ) • bracket rootA rootB:=by
  simp only [field,wedge,bracket,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub]
  push_cast
  module
lemma true_wedge_gram(u v:RealSix):
   (∑I:Fin 6,∑J:Fin 6,(wedge u v I J)^2)=2*(massSq u*massSq v-(dot u v)^2):=by
  have W:=wedge_gram u (fun I=>(v I:ℂ))
  have L:longitudinal u (fun I=>(v I:ℂ))=(dot u v:ℂ):=by
    simp only [longitudinal,dot,←Complex.ofReal_mul,←Complex.ofReal_sum]
  have R:rootNormSq (fun I=>(v I:ℂ))=massSq v:=by
    simp only [rootNormSq,massSq,Complex.normSq_ofReal,pow_two]
  have E:wedgeSq u (fun I=>(v I:ℂ))=∑ I:Fin 6,∑ J:Fin 6,(wedge u v I J)^2:=by
    unfold wedgeSq wedge
    simp only [←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.normSq_ofReal]
    apply sum_congr rfl;intro I _;apply sum_congr rfl;intro J _;ring
  rw [L,R,E,Complex.normSq_ofReal] at W
  simpa only [pow_two] using W

theorem actual_two_root_quartic {g:ℝ}(gn:g≠0)(x y:ℝ)(u v:RealSix):
  scalarPotential g (field g x y u v)=g^2*x^2*y^2*(massSq u*massSq v-(dot u v)^2):=by
  rw [scalarPotential_eq_HS g (field_H g x y u v)]
  simp_rw [actual_bracket,frobeniusSq_real_smul,true_color_norm,
    show ∀I J:Fin 6,(g^2*x*y*wedge u v I J)^2*2=(2*g^4*x^2*y^2)*(wedge u v I J)^2 by intro I J;ring]
  simp_rw [←Finset.mul_sum]
  rw [true_wedge_gram]
  field_simp [gn] <;>ring
lemma unit_mode(b:FullScalarFrame)(j:Fin 5):massSq (mode b j)=1:=by
  rw [←dot_self_mass,mode_orthonormal,if_pos rfl]
lemma cross_overlap {d e:RealSix}(hd:d≠0)(he:e≠0){a b:FullScalarFrame}(A:adapted d a)(B:adapted e b):
   (∑i:Fin 5,∑j:Fin 5,(dot (mode a i) (mode b j))^2)=4+(dot (unitD d) (unitD e))^2:=by
  have row(i:Fin 5):(∑j:Fin 5,(dot (mode a i) (mode b j))^2)=1-(dot (unitD e) (mode a i))^2:=by
    have E:=actual_frame_parseval he B (mode a i)
    rw [orthPart_sq he,unit_mode] at E
    calc
      _=∑j:Fin 5,coefficient b (mode a i) j^2:=by
        apply sum_congr rfl;intro j _;unfold coefficient;rw [symmetric_dot (mode a i)]
      _=_:=E
  simp_rw [row]
  rw [sum_sub_distrib]
  have E:=actual_frame_parseval hd A (unitD e)
  rw [orthPart_sq hd,←dot_self_mass,unitD_sq he] at E
  have C:(∑i:Fin 5,(dot (unitD e) (mode a i))^2)=1-(dot (unitD d) (unitD e))^2:=by
    simpa only [coefficient,symmetric_dot (unitD e)] using E
  rw [C]
  norm_num
  ring

theorem physical_transverse_quartic_sum {g:ℝ}(gn:g≠0)(x y:ℝ)(p:Positions 3)
    (hd:displacement p 0 1≠0)(he:displacement p 1 2≠0)
    {a b:FullScalarFrame}(A:adapted (displacement p 0 1) a)(B:adapted (displacement p 1 2) b):
    (∑i:Fin 5,∑j:Fin 5,scalarPotential g (field g x y (mode a i) (mode b j)))=
      g^2*x^2*y^2*(21-(dot (unitD (displacement p 0 1)) (unitD (displacement p 1 2)))^2):=by
  simp_rw [actual_two_root_quartic gn,unit_mode,one_mul]
  simp only [←mul_sum]
  congr 1
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [cross_overlap hd he A B]
  ring
#print axioms true_color_norm
#print axioms actual_two_root_quartic
#print axioms physical_transverse_quartic_sum
end AdS5CFT4.Moduli.CoulombTwoRoot
