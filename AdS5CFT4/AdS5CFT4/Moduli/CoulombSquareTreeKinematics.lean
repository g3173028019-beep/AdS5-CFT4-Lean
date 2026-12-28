import AdS5CFT4.Moduli.CoulombLongitudinalKinematics
import AdS5CFT4.Moduli.CoulombTenOrderedTree
/-! A genuinely noncolliding four-color square in the six
eigenvalue coordinates, unit side in mass units, with real
2→2 momentum at right angle. The ten-label covectors encode
the actual four W mass differences, not arbitrary extra momenta. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombLongitudinal.Square
open Gauge ScalarPhoton Finset Real
open scoped BigOperators

def vac:Positions 4:=![![0,0,0,0,0,0],![1,0,0,0,0,0],
    ![1,1,0,0,0,0],![0,1,0,0,0,0]]
def packCov(u:V4)(v:Fin 6→ℝ):Cov10:=Sum.elim u v
def p1(E k:ℝ):V4:=![E,0,0,k]
def p2(E k:ℝ):V4:=![E,0,0,-k]
def p3(E k:ℝ):V4:=![-E,-k,0,0]
def p4(E k:ℝ):V4:=![-E,k,0,0]
def P(E k:ℝ):Cov10:=packCov ![-E,0,0,k] ![1,0,0,0,0,0]
def Q(E k:ℝ):Cov10:=packCov ![-E,0,0,-k] ![0,1,0,0,0,0]
def R(E k:ℝ):Cov10:=packCov ![E,-k,0,0] ![-1,0,0,0,0,0]
def S(E k:ℝ):Cov10:=packCov ![E,k,0,0] ![0,-1,0,0,0,0]
def transY:Cov10:=packCov ![0,0,1,0] 0
def scalarA:Cov10:=packCov 0 ![1,0,0,0,0,0]
def longitudinal(E k:ℝ):Cov10:=packCov ![-k,0,0,E] 0

theorem actual_square_roots(E k:ℝ):
    fullMomentum vac 0 1 (p1 E k)=P E k ∧
    fullMomentum vac 1 2 (p2 E k)=Q E k ∧
    fullMomentum vac 2 3 (p3 E k)=R E k ∧
    fullMomentum vac 3 0 (p4 E k)=S E k:=by
  constructor
  · funext i; cases i with
    | inl μ=>fin_cases μ <;>norm_num [fullMomentum,packCov,p1,P,lower,eta]
    | inr I=>fin_cases I <;>norm_num [fullMomentum,packCov,P,vac,displacement]
  constructor
  · funext i; cases i with
    | inl μ=>fin_cases μ <;>norm_num [fullMomentum,packCov,p2,Q,lower,eta]
    | inr I=>fin_cases I <;>norm_num [fullMomentum,packCov,Q,vac,displacement]
  constructor
  · funext i; cases i with
    | inl μ=>fin_cases μ <;>norm_num [fullMomentum,packCov,p3,R,lower,eta]
    | inr I=>fin_cases I <;>norm_num [fullMomentum,packCov,R,vac,displacement]
  · funext i; cases i with
    | inl μ=>fin_cases μ <;>norm_num [fullMomentum,packCov,p4,S,lower,eta]
    | inr I=>fin_cases I <;>norm_num [fullMomentum,packCov,S,vac,displacement]

theorem actual_square_polarizations(E k:ℝ):
    goldAxis vac 0 1 1=scalarA ∧ embeddingLong 1 E k=longitudinal E k:=by
  constructor
  · funext i
    cases i with
    | inl μ=>rfl
    | inr I=>fin_cases I <;>norm_num [goldAxis,vac,displacement,packCov,scalarA]
  · funext i
    cases i with
    | inl μ=>fin_cases μ <;>norm_num [embeddingLong,longPol,lower,eta,longitudinal,packCov]
    | inr I=>rfl

theorem square_cons(E k:ℝ):P E k+Q E k+R E k+S E k=0:=by
  funext i
  cases i with
  | inl μ=>fin_cases μ <;>norm_num [P,Q,R,S,packCov,Pi.add_apply,Pi.zero_apply] <;>ring
  | inr I=>fin_cases I <;>norm_num [P,Q,R,S,packCov,Pi.add_apply,Pi.zero_apply]

theorem square_dot_shell(E k:ℝ):
    dot10 (P E k) (P E k)= -E^2+k^2+1 ∧
    dot10 (Q E k) (Q E k)= -E^2+k^2+1 ∧
    dot10 (R E k) (R E k)= -E^2+k^2+1 ∧
    dot10 (S E k) (S E k)= -E^2+k^2+1:=by
  norm_num [dot10,weight10,eta,P,Q,R,S,packCov,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_succ]
  <;> ring <;> simp

theorem square_dot_transverse(E k:ℝ):
    dot10 (Q E k) transY=0 ∧ dot10 (R E k) transY=0 ∧ dot10 (S E k) scalarA=0:=by
  norm_num [dot10,weight10,eta,Q,R,S,transY,scalarA,packCov,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_succ]

theorem square_denom(E k:ℝ):
    summedMomentum (P E k) (Q E k)= -4*E^2+2 ∧
    summedMomentum (Q E k) (R E k)=2*k^2+2:=by
  norm_num [summedMomentum,dot10,weight10,eta,P,Q,R,packCov,Pi.add_apply,Fintype.sum_sum_type,
    Fin.sum_univ_four,Fin.sum_univ_succ]
  <;> ring <;> simp

theorem square_nonexceptional {E k:ℝ}(shell:E^2=1+k^2):
    summedMomentum (P E k) (Q E k)≠0 ∧ summedMomentum (Q E k) (R E k)≠0:=by
  rw [(square_denom E k).1,(square_denom E k).2]
  constructor <;>intro h <;>nlinarith [sq_nonneg k]

theorem square_exact_Ward {E k:ℝ}(shell:E^2=1+k^2):
    orderedTree (P E k) (Q E k) (R E k) (S E k) (P E k) transY transY scalarA=0:=by
  obtain ⟨p,q,r,s⟩:=square_dot_shell E k
  obtain ⟨v,w,z⟩:=square_dot_transverse E k
  obtain ⟨sn,tn⟩:=square_nonexceptional shell
  apply actual_ordered_tree_Ward _ _ _ _ _ _ _ (square_cons E k)
  · linarith
  · linarith
  · linarith
  · linarith
  · exact v
  · exact w
  · exact z
  · exact sn
  · exact tn

#print axioms actual_square_roots
#print axioms square_exact_Ward
end AdS5CFT4.Moduli.CoulombLongitudinal.Square
