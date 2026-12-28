import AdS5CFT4.SUSY.RankWallOSpAlgebra
import AdS5CFT4.SUSY.ConformalPfaffian
/-! The real symplectic twistor form of the selected D3-D5
osp(4|4) algebra has a concrete primitive exterior-square
carrier of signature (3,2): the five-dimensional defining
quadratic space of the AdS4 isometry group. We re-use the
previous arbitrary-matrix Pfaffian congruence theorem rather
than re-expanding its determinant. No assertion about global
Spin group covers or the quantum defect representation.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.RankOSp
open AdS5CFT4.SUSY.Scalar AdS5CFT4.SUSY.ProjectiveSix IIBSpin

def J4:FourByFour:=!![0,0,1,0;0,0,0,1;-1,0,0,0;0,-1,0,0]
lemma J4_actual:J4=J.submatrix flavorIx flavorIx:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [J4,J,flavorIx,Matrix.one_apply]
lemma J4_skew:J4ᵀ= -J4:=by ext i j;fin_cases i <;>fin_cases j <;>norm_num [J4]
lemma J4_pf:pf J4= -1:=by norm_num [pf,J4]
def Primitive(M:FourByFour):Prop:=Mᵀ= -M ∧ entryReal M ∧ polar J4 M=0
def SympGroup(A:FourByFour):Prop:=entryReal A ∧ transform A J4=J4

lemma det_symp(A:FourByFour)(h:SympGroup A):A.det=1:=by
 have E:=transform_pf A J4 J4_skew
 rw [h.2,J4_pf,mul_neg,mul_one,neg_inj] at E
 exact E.symm
lemma primitive_preserve(A M:FourByFour)(ha:SympGroup A)(hm:Primitive M):Primitive (transform A M):=by
 refine ⟨transform_skew A M hm.1,?_,?_⟩
 · unfold transform
   exact real_mul _ _ (real_mul _ _ ha.1 hm.2.1) (real_transpose _ ha.1)
 · calc
    polar J4 (transform A M)=polar (transform A J4) (transform A M):=by rw [ha.2]
    _=A.det*polar J4 M:=polar_transform A J4 M J4_skew hm.1
    _=0:=by rw [hm.2.2,mul_zero]

def Pack5(x:Fin 5→ℝ):FourByFour:=
 let a:ℂ:=x 0+x 1;let e:ℂ:=x 0-x 1
 let b:ℂ:=x 2;let c:ℂ:=x 3+x 4;let d:ℂ:=x 3-x 4
 !![0,a,b,c;-a,0,d,-b;-b,-d,0,e;-c,b,-e,0]
def q32(x:Fin 5→ℝ):ℝ:=x 0^2-x 1^2+x 2^2+x 3^2-x 4^2
lemma pf_primitive(M:FourByFour):polar J4 M= -(M 0 2+M 1 3):=by
 simp [polar,pf,J4];ring
lemma pack_primitive(x:Fin 5→ℝ):Primitive (Pack5 x):=by
 refine ⟨?_,?_,?_⟩
 · ext i j;fin_cases i<;>fin_cases j<;>simp [Pack5,Matrix.transpose_apply]
 · unfold entryReal
   ext i j;fin_cases i<;>fin_cases j<;>simp [Pack5,mbar,Matrix.map_apply]
 · rw [pf_primitive];simp [Pack5]
theorem pack_pf(x:Fin 5→ℝ):pf (Pack5 x)=(q32 x:ℂ):=by
 simp [pf,Pack5,q32];push_cast;ring

def Read5(M:FourByFour):Fin 5→ℝ:=
 ![(M 0 1+M 2 3).re/2,(M 0 1-M 2 3).re/2,(M 0 2).re,
  (M 0 3+M 1 2).re/2,(M 0 3-M 1 2).re/2]
lemma read_pack(x:Fin 5→ℝ):Read5 (Pack5 x)=x:=by
 ext i;fin_cases i<;>simp [Read5,Pack5,Complex.add_re,Complex.sub_re,Complex.ofReal_re]<;>ring
lemma real_entry_cast(M:FourByFour)(h:entryReal M)(i j:Fin 4):
 ((M i j).re:ℂ)=M i j:=by
 have E:=congrArg (fun M:FourByFour=>M i j) h
 change star (M i j)=M i j at E
 apply Complex.ext
 · simp
 · have F:=congrArg Complex.im E
   simp [Complex.star_def] at F
   simp;linarith
lemma read_reconstruct(M:FourByFour)(h:Primitive M):Pack5 (Read5 M)=M:=by
 have K:=h.1
 have E:=h.2.2
 rw [pf_primitive,neg_eq_zero] at E
 have B:M 1 3= -(M 0 2):=eq_neg_of_add_eq_zero_right E
 have diag(i:Fin 4):M i i=0:=by linear_combination (1/2:ℂ)*skew_reverses K i i
 ext i j;fin_cases i<;>fin_cases j<;>
 simp [Pack5,Read5,Complex.add_re,Complex.sub_re,real_entry_cast M h.2.1,diag,B,
  skew_reverses K 0 1,skew_reverses K 0 2,skew_reverses K 0 3,skew_reverses K 1 2,
  skew_reverses K 1 3,skew_reverses K 2 3] <;>ring
def act5(A:FourByFour)(x:Fin 5→ℝ):Fin 5→ℝ:=Read5 (transform A (Pack5 x))
theorem actual_adS4_isometry(A:FourByFour)(ha:SympGroup A)(x:Fin 5→ℝ):
 q32 (act5 A x)=q32 x:=by
 have E:=primitive_preserve A (Pack5 x) ha (pack_primitive x)
 have F:Pack5 (act5 A x)=transform A (Pack5 x):=read_reconstruct _ E
 have Q:(q32 (act5 A x):ℂ)=(q32 x:ℂ):=by
  rw [←pack_pf,F,transform_pf _ _ (pack_primitive x).1,det_symp A ha,one_mul,pack_pf]
 exact_mod_cast Q

#print axioms J4_actual
#print axioms read_reconstruct
#print axioms actual_adS4_isometry
end AdS5CFT4.SUSY.Super.RankOSp
