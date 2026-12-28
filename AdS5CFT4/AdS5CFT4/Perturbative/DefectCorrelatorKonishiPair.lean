import AdS5CFT4.Perturbative.DefectCorrelatorWord
import AdS5CFT4.Perturbative.DefectKonishiNormalizedJet

/-! The actual selected mixed-dimension Konishi length-four
descendant and length-two SO6-singlet first connected contraction.
The latter's factor 2 comes from literal matrix variation, rather
than a supplied one-point proportionality. The physical single
scalar propagator p6 is the only spacetime source left. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectCorrelator
open Matrix Finset
open AdS5CFT4.Localization.RankJumpNahm (M X Y)
open AdS5CFT4.Perturbative.DefectKonishi (tr4_smul K tr4 true_K_XY)

theorem trace_quad_jet {k:ℕ}(T F:M k)(r:ℂ):
    ((T+r•F)*(T+r•F)).trace=(T*T).trace+2*r*(T*F).trace+r^2*(F*F).trace:=by
  simp only [add_mul,mul_add,Matrix.trace_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.trace_smul,smul_eq_mul,Matrix.trace_mul_comm F T]
  ring

def classicalSix(k:ℕ)(y:ℝ)(i:Fin 6):M k :=
  if i=0 then classical k y 0 else if i=1 then classical k y 1 else
  if i=2 then classical k y 2 else 0

theorem actual_K2_linear(k:ℕ)(y:ℝ)(F:Fin 6→M k)(r:ℂ):
    (∑i:Fin 6,((classicalSix k y i+r•F i)*(classicalSix k y i+r•F i)).trace)=
      (∑i:Fin 6,(classicalSix k y i*classicalSix k y i).trace)+
      2*r*((classical k y 0*F 0).trace+(classical k y 1*F 1).trace+
        (classical k y 2*F 2).trace)+r^2*(∑i:Fin 6,(F i*F i).trace):=by
  simp_rw [trace_quad_jet,sum_add_distrib,←mul_sum]
  norm_num [classicalSix,Fin.sum_univ_succ] <;> ring_nf <;> tauto

def blockWord:List (Fin 3):=[0,0,1,1]
def alternatingWord:List (Fin 3):=[0,1,0,1]
def K4tree(k:ℕ)(x:ℝ):ℂ:=treeWord k x blockWord-treeWord k x alternatingWord

theorem literal_K4tree(k:ℕ)(x:ℝ):
    K4tree k x=K (((x:ℂ)⁻¹)•X k) (((x:ℂ)⁻¹)•Y k):=by
  unfold K4tree blockWord alternatingWord treeWord
  norm_num [product,classical,generator,K,tr4,Matrix.mul_assoc]

theorem actual_K4tree(k:ℕ)(x:ℝ)(hx:x≠0):
    K4tree k x=(k:ℂ)*((k:ℂ)^2-1)/(24*(x:ℂ)^4):=by
  rw [literal_K4tree]
  unfold K
  simp only [tr4_smul]
  rw [←mul_sub]
  change ((x:ℂ)⁻¹)^4*K (X k) (Y k)=_
  rw [true_K_XY]
  field_simp [Complex.ofReal_ne_zero.mpr hx] <;>ring

def mixedPair(k:ℕ)(p0 p6:ℂ)(x y:ℝ):ℂ:=
  oneContraction k p0 p6 x y blockWord-oneContraction k p0 p6 x y alternatingWord

theorem actual_mixed_pair(k:ℕ)(K0:2≤k)(p0 p6:ℂ)(x y:ℝ)(hx:x≠0)(hy:y≠0):
    mixedPair k p0 p6 x y=p6*(k:ℂ)*((k:ℂ)^2-1)/(3*(x:ℂ)^3*(y:ℂ)):=by
  unfold mixedPair
  rw [actual_one_contraction k K0 p0 p6 x y hx,actual_one_contraction k K0 p0 p6 x y hx]
  simp only [blockWord,alternatingWord,List.length_cons,List.length_nil]
  norm_num
  -- Factor the literal pair of trace words before inserting its value.
  have E:treeWord k x [0,0,1,1]-treeWord k x [0,1,0,1]=K4tree k x:=rfl
  rw [←mul_sub,E,actual_K4tree k x hx]
  field_simp [Complex.ofReal_ne_zero.mpr hx,Complex.ofReal_ne_zero.mpr hy]
  <;>ring

#print axioms actual_K2_linear
#print axioms actual_K4tree
#print axioms actual_mixed_pair
end AdS5CFT4.Perturbative.DefectCorrelator
