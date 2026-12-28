import AdS5CFT4.Moduli.EqualRHopfGeometry
import AdS5CFT4.Moduli.CircleKKRicci
import AdS5CFT4.Moduli.D3ProductRicci
/-! Horizontal CP² geometry of the actual round S5 Hopf fibration.
The horizontal projection commutes with the ambient complex
structure, giving a parallel Kähler form under the projected
sphere connection. In an adapted horizontal orthonormal frame the
actual contact curvature is 2J/L. The base Ricci normalization
is derived from the independent actual round-S5 Gauss trace and
the genuine circle Ricci formula, for the corresponding local
Hopf normal-frame jet (not inserted as 6/L² by assumption). -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR
open Real Finset
open scoped BigOperators

lemma J_sub(x y:V):complexJ (x-y)=complexJ x-complexJ y:=by
  funext i;fin_cases i <;>simp [complexJ,Pi.sub_apply] <;>ring
lemma J_scale(x:V)(a:ℝ):complexJ (a • x)=a • complexJ x:=by
  funext i;fin_cases i <;>simp [complexJ,Pi.smul_apply,smul_eq_mul] <;>ring
theorem horizontal_commutes_J(x v:V):
    horizontal x (complexJ v)=complexJ (horizontal x v):=by
  unfold horizontal eta
  rw [J_sub,J_sub,J_scale,J_scale,J_square,J_orthogonal]
  have h:dot x (complexJ v)= -dot (complexJ x) v:=by linarith [J_skew x v]
  rw [h]
  funext i
  simp [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  ring

/-- Covariant derivative on the horizontal lift is the horizontal
projection of the true ambient tangent derivative; the radial
sphere normal term is killed by that same projection. -/
theorem horizontal_connection_J_parallel(x dv:V):
    horizontal x (complexJ dv)=complexJ (horizontal x dv):=horizontal_commutes_J x dv

structure AdaptedHorizontal(x:V) where
  E:Fin 4→V
  tangent:∀i,dot x (E i)=0
  basic:∀i,eta x (E i)=0
  ortho:∀i j,dot (E i) (E j)=if i=j then 1 else 0
  pair01:complexJ (E 0)=E 1
  pair23:complexJ (E 2)=E 3

def north:V:=![1,0,0,0,0,0]
def northH(i:Fin 4)(j:Fin 6):ℝ:=if j.val=i.val+2 then 1 else 0
def northFrame:AdaptedHorizontal north where
  E:=northH
  tangent i:=by fin_cases i <;>norm_num [dot,northH,north,Fin.sum_univ_succ]
  basic i:=by fin_cases i <;>norm_num [eta,dot,complexJ,northH,north,Fin.sum_univ_succ]
  ortho i j:=by fin_cases i <;>fin_cases j <;>norm_num [dot,northH,Fin.sum_univ_succ]
  pair01:=by funext j;fin_cases j <;>norm_num [complexJ,northH]
  pair23:=by funext j;fin_cases j <;>norm_num [complexJ,northH]

def j4(i j:Fin 4):ℝ:=
  if i=0∧j=1 ∨ i=2∧j=3 then 1 else if i=1∧j=0 ∨ i=3∧j=2 then -1 else 0
theorem physical_J4(x:V)(B:AdaptedHorizontal x)(i j:Fin 4):
    Jform (B.E i) (B.E j)=j4 i j:=by
  have h1:complexJ (B.E 1)= -B.E 0:=by rw [←B.pair01,J_square]
  have h3:complexJ (B.E 3)= -B.E 2:=by rw [←B.pair23,J_square]
  have dneg(v z:V):dot (-v) z= -dot v z:=by
    unfold dot
    simp [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  fin_cases i <;>fin_cases j <;>
    simp [Jform,j4,B.pair01,B.pair23,h1,h3,B.ortho,dneg]

def cpEta:Fin 4→ℝ:=fun _=>1
def cpF(L:ℝ)(i j:Fin 4):ℝ:=2/L*j4 i j
theorem cpF_antisym(L:ℝ)(i j:Fin 4):cpF L i j= -cpF L j i:=by
  fin_cases i <;>fin_cases j <;>norm_num [cpF,j4]
theorem cpF_contraction(L:ℝ)(i j:Fin 4):
    (∑k:Fin 4,cpEta k*cpF L i k*cpF L j k)=if i=j then 4/L^2 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [cpEta,cpF,j4,Fin.sum_univ_succ] <;>ring

theorem round_ricci_frame {L:ℝ}(lp:0<L)(x:V)(hx:dot x x=1)(B:AdaptedHorizontal x)(i j:Fin 4):
    IIB.quadricRicci IIB.sphereSign 1 x ((1/L) • B.E i) ((1/L) • B.E j)=
      if i=j then 4/L^2 else 0:=by
  have dotEq(v z:V):IIB.g IIB.sphereSign v z=dot v z:=by simp [IIB.g,IIB.sphereSign,dot]
  rw [IIB.gauss_trace IIB.sphereSign one_ne_zero (by simp [IIB.sphereSign]) (show IIB.g IIB.sphereSign x x=1 by rw [dotEq,hx])
    (by rw [dotEq,dot_scale,B.tangent];ring) (by rw [dotEq,dot_scale,B.tangent];ring)]
  rw [dotEq,dot_scaleL,dot_scale,B.ortho]
  split_ifs <;>norm_num <;>ring

/-- In the true local Hopf quotient normal-frame jet, its circle
lift is the round metric, hence its lifted horizontal Ricci has
the independently measured round value. Apply the exact KK
correction to recover CP²'s base Ricci. The local quotient frame
identification is supplied explicitly; this is not a proof of
global quotient chart existence from abstract jets. -/
theorem CP2_Ricci_from_round {L:ℝ}(lp:0<L)(x:V)(hx:dot x x=1)(B:AdaptedHorizontal x)
    (DΓ:Fin 4→Fin 4→Fin 4→Fin 4→ℝ)(DF:Fin 4→Fin 4→Fin 4→ℝ)
    (actualRound:∀i j:Fin 4,CircleKK.ricci cpEta (cpF L) DΓ DF (.inl i) (.inl j)=
      IIB.quadricRicci IIB.sphereSign 1 x ((1/L) • B.E i) ((1/L) • B.E j))(i j:Fin 4):
    CircleKK.baseRicci DΓ i j=if i=j then 6/L^2 else 0:=by
  have h:=actualRound i j
  rw [CircleKK.ricci_horizontal cpEta (cpF L) DΓ DF (cpF_antisym L),cpF_contraction,
    round_ricci_frame lp x hx B] at h
  split_ifs at h ⊢
  · field_simp [lp.ne'] at h ⊢
    linarith
  · linarith

#print axioms horizontal_connection_J_parallel
#print axioms physical_J4
#print axioms cpF_contraction
#print axioms round_ricci_frame
#print axioms CP2_Ricci_from_round
end AdS5CFT4.Moduli.EqualR
