import Mathlib
noncomputable section
open Matrix
namespace AdS5CFT4.Moduli.D3DyonicTwoScalar
abbrev V:=Fin 3→ℝ
abbrev M:=Matrix (Fin 3) (Fin 3) ℝ
abbrev M4:=Matrix (Fin 4) (Fin 4) ℝ
def dot(a b:V):ℝ:=a 0*b 0+a 1*b 1+a 2*b 2
def sq(a:V):ℝ:=dot a a
def cross(a b:V):V:=![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def skew(b:V):M:=!![0,b 2,-b 1;-b 2,0,b 0;b 1,-b 0,0]
def rank(a:V):M:=Matrix.vecMulVec a a
def gram(u v e:V):M:=1+rank u+rank v-rank e
def spatial(u v b:V):M:=1+rank u+rank v+skew b
def timeBlock(e:V)(S:M):M4:=!![-1,e 0,e 1,e 2;-e 0,S 0 0,S 0 1,S 0 2;-e 1,S 1 0,S 1 1,S 1 2;-e 2,S 2 0,S 2 1,S 2 2]
def original(u v e b:V):M4:=timeBlock e (spatial u v b)

theorem actual_schur(e:V)(S:M):-(timeBlock e S).det=(S-rank e).det:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [timeBlock,rank,Matrix.det_fin_three,Matrix.vecMulVec_apply,Matrix.submatrix,Fin.succAbove,Fin.succ,Matrix.sub_apply]
  ring

theorem actual_gram_sym(u v e:V)(i j:Fin 3):gram u v e j i=gram u v e i j:=by
  by_cases h:i=j
  · subst j;rfl
  · simp [gram,rank,Matrix.one_apply,Matrix.vecMulVec_apply,h,Ne.symm h] <;> ring

theorem actual_skew_det(S:M)(hs:∀i j,S j i=S i j)(b:V):
    (S+skew b).det=S.det+dot b (S.mulVec b):=by
  simp [Matrix.det_fin_three,skew,dot,Matrix.mulVec,dotProduct,Fin.sum_univ_three,hs 0 1,hs 0 2,hs 1 2]
  ring

theorem actual_gram_det(u v e:V):(gram u v e).det=
    1+sq u+sq v-sq e+sq (cross u v)-sq (cross u e)-sq (cross v e)-(dot e (cross u v))^2:=by
  norm_num [gram,rank,Matrix.det_fin_three,Matrix.one_apply,Matrix.vecMulVec_apply,sq,dot,cross]
  ring

theorem actual_quad(u v e b:V):dot b ((gram u v e).mulVec b)=sq b+(dot u b)^2+(dot v b)^2-(dot e b)^2:=by
  norm_num [gram,rank,dot,sq,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.one_apply,Matrix.vecMulVec_apply]
  ring

def common(u v e b:V):ℝ:=1+sq u+sq v-sq e+sq b+sq (cross u v)-sq (cross u e)-sq (cross v e)+(dot u b)^2+(dot v b)^2-(dot e b)^2
def alternateExpression(u v e b:V):ℝ:=common u v e b+(dot e (cross u v))^2

theorem actual_offshell(u v e b:V):-(original u v e b).det=common u v e b-(dot e (cross u v))^2:=by
  unfold original
  rw [actual_schur]
  have H:spatial u v b-rank e=gram u v e+skew b:=by unfold spatial gram;abel
  rw [H,actual_skew_det _ (actual_gram_sym u v e),actual_gram_det,actual_quad]
  unfold common;ring

theorem alternative_deficit(u v e b:V):alternateExpression u v e b-(-(original u v e b).det)=2*(dot e (cross u v))^2:=by
  rw [actual_offshell];unfold alternateExpression;ring

theorem literal_nondegenerate_witness:
    -(original ![1,0,0] ![0,1,0] ![0,0,1/2] ![0,0,0]).det=3 ∧
      alternateExpression ![1,0,0] ![0,1,0] ![0,0,1/2] ![0,0,0]=7/2:=by
  rw [actual_offshell]
  norm_num [alternateExpression,common,sq,dot,cross]

theorem actual_BPS(u v:V):-(original u v u v).det=(1+sq v)^2:=by
  rw [actual_offshell]
  norm_num [common,sq,dot,cross]
  ring

theorem BPS_error_firstJet(u v e b:ℝ→V)(j:ℝ)(E:e 0=u 0)
    (h:HasDerivAt (fun t=>dot (e t) (cross (u t) (v t))) j 0):
    HasDerivAt (fun t=>alternateExpression (u t) (v t) (e t) (b t)-(-(original (u t) (v t) (e t) (b t)).det)) 0 0:=by
  simp_rw [alternative_deficit]
  have Z:dot (e 0) (cross (u 0) (v 0))=0:=by rw [E];norm_num [dot,cross];ring
  simpa [Z] using (h.pow 2).const_mul 2
#print axioms actual_schur
#print axioms actual_offshell
#print axioms literal_nondegenerate_witness
#print axioms actual_BPS
#print axioms BPS_error_firstJet
end AdS5CFT4.Moduli.D3DyonicTwoScalar
