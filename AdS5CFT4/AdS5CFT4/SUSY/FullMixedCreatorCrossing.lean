import AdS5CFT4.SUSY.FullMixedCreatorDerivatives

/-! Commuting an outgoing ordered physical pair across a
spectator trace uses its exact Koszul parity, including
individual SU-projected creators. For an even two-site
source the two crossings (removal and recreation) cancel. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset BigOperators
open scoped Classical

lemma create_su_exchange {K L N:ℕ}(p q:MMode K L N)(W:Mix K L N):
    create p (suCreator q.1 q.2 W)=
      koszul p.1 q.1 • suCreator q.1 q.2 (create p W):=by
  unfold suCreator projectedMode modeLinear
  simp only [LinearMap.coe_mk,AddHom.coe_mk,Cmat,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_sum,smul_smul]
  apply sum_congr rfl
  intro r _
  have H:=congrArg (fun A:Op K L N=>A W) (creation_exchange p (q.1,r))
  simp only [Module.End.mul_apply,LinearMap.smul_apply] at H
  rw [H,smul_smul,mul_comm]

theorem actual_creator_cross {K L N:ℕ}(p:MMode K L N)(w:Word K L N)(W:Mix K L N):
    create p (suWordOp w W)=crossing p.1 w • suWordOp w (create p W):=by
  induction w with
  | nil=>simp [suWordOp,crossing,Module.End.one_apply]
  | cons q qs IH=>
    simp only [suWordOp,Module.End.mul_apply,create_su_exchange,IH,crossing,List.map_cons,
      List.prod_cons,map_smul,smul_smul]

def pairCross {K L N:ℕ}(u:Packet K L N)(w:Word K L N):ℂ:=
  crossing (first u).1 w*crossing (second u).1 w

lemma actual_pair_cross {K L N:ℕ}(u:Packet K L N)(w:Word K L N)(W:Mix K L N):
    pairCreate u (suWordOp w W)=pairCross u w • suWordOp w (pairCreate u W):=by
  simp only [pairCreate,Module.End.mul_apply,actual_creator_cross,map_smul,smul_smul,pairCross]
  rw [mul_comm]

lemma crossing_square {K L N:ℕ}(p:Label K L)(w:Word K L N):
    crossing p w*crossing p w=1:=by
  induction w with
  | nil=>simp [crossing]
  | cons q qs IH=>
    simp only [crossing,List.map_cons,List.prod_cons] at *
    calc
      _=(koszul p q.1*koszul p q.1)*
          ((List.map (fun r=>koszul p r.1) qs).prod*(List.map (fun r=>koszul p r.1) qs).prod):=by ring
      _=1:=by rw [k_square,IH,one_mul]

lemma koszul_pair_read {K L:ℕ}(a b c d x:Label K L)
    (P:pairParity (a,b)=pairParity (c,d)):
    koszul a x*koszul b x=koszul c x*koszul d x:=by
  unfold pairParity at P
  unfold koszul
  cases A:odd a <;>cases B:odd b <;>cases C:odd c <;>cases D:odd d <;>
    cases X:odd x <;>simp [A,B,C,D,X] at P ⊢

lemma pairCross_eq {K L N:ℕ}(u v:Packet K L N)(w:Word K L N)
    (P:pairParity u.1=pairParity v.1):pairCross u w=pairCross v w:=by
  induction w with
  | nil=>simp [pairCross,crossing]
  | cons q qs IH=>
    have A:=koszul_pair_read u.1.1 u.1.2 v.1.1 v.1.2 q.1 P
    unfold pairCross at IH ⊢
    simp only [first,second] at IH
    simp only [crossing,List.map_cons,List.prod_cons]
    change (koszul u.1.1 q.1*crossing u.1.1 qs)*(koszul u.1.2 q.1*crossing u.1.2 qs)=
      (koszul v.1.1 q.1*crossing v.1.1 qs)*(koszul v.1.2 q.1*crossing v.1.2 qs)
    linear_combination (crossing u.1.1 qs*crossing u.1.2 qs)*A+
      (koszul v.1.1 q.1*koszul v.1.2 q.1)*IH

lemma pairCross_square {K L N:ℕ}(u:Packet K L N)(w:Word K L N):
    pairCross u w*pairCross u w=1:=by
  unfold pairCross
  calc
    _=(crossing (first u).1 w*crossing (first u).1 w)*
       (crossing (second u).1 w*crossing (second u).1 w):=by ring
    _=1:=by rw [crossing_square,crossing_square,one_mul]

theorem actual_right_spectator {K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(he:evenDensity h)
    (u v:Packet K L N)(w:Word K L N)(W:Mix K L N):
    coefficient h u v • pairCreate u (pairCross v w • suWordOp w (pairRemove v W))=
    coefficient h u v • suWordOp w (ordered u v W):=by
  by_cases H:h u.1 v.1=0
  · simp [coefficient,H]
  · rw [map_smul,actual_pair_cross,pairCross_eq v u w (he u.1 v.1 H).symm]
    simp only [smul_smul,mul_assoc,pairCross_square,mul_one]
    rfl

#print axioms actual_creator_cross
#print axioms pairCross_eq
#print axioms actual_right_spectator
end AdS5CFT4.SUSY.FullMixed
