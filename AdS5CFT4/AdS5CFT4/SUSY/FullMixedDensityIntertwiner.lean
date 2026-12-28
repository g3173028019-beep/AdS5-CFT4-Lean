import AdS5CFT4.SUSY.FullMixedPairRepresentation
import AdS5CFT4.SUSY.FullMixedIntertwiner
import AdS5CFT4.SUSY.FullMixedSU
/-! Lift an actual two-site homogeneous supercharge
intertwiner to the exact all-length finite-color one-loop
SU source. Only an even pair density and its true finite
pair commutator are needed; these are explicitly physical
inputs on the chosen closed cut. No assertion of an
unmeasured all-sector density or higher-loop conservation. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (color)
def evenDensity{K L:ℕ}(h:LPair K L→LPair K L→ℂ):Prop:=
 ∀u v,h u v≠0→pairParity u=pairParity v
def pairInvariant{K L:ℕ}(a b:Label K L)(h:LPair K L→LPair K L→ℂ):Prop:=
 ∀u v,(∑x:LPair K L,pairRep a b u x*h x v)=∑x:LPair K L,h u x*pairRep a b x v
def pairVertex{K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(r s:CPair N):Op K L N:=
 Intertwiner.vertex h (fun u=>pairCreate (u,r)) (fun v=>pairRemove (v,s))
theorem true_pair_intertwining{K L N:ℕ}(a b:Label K L)(h:LPair K L→LPair K L→ℂ)
 (E:evenDensity h)(J:pairInvariant a b h)(r s:CPair N):
 flavorE a b*pairVertex h r s=pairVertex h r s*flavorE a b:=by
 unfold pairVertex
 exact Intertwiner.true_intertwiner (flavorE a b) (fun u=>pairCreate (u,r)) (fun v=>pairRemove (v,s))
  h (pairRep a b) (pairSign a b) (fun u=>true_pair_create a b u r) (fun v=>true_pair_remove a b v s)
  (fun u v H=>even_pair_sign a b u v (E u v H)) J
lemma swap4{A B V:Type*}[Fintype A][Fintype B][AddCommMonoid V](f:A→B→A→B→V):
 (∑u:A,∑r:B,∑v:A,∑s:B,f u r v s)=∑r:B,∑s:B,∑u:A,∑v:A,f u r v s:=by
 calc
  _=∑r:B,∑u:A,∑v:A,∑s:B,f u r v s:=Finset.sum_comm
  _=∑r:B,∑u:A,∑s:B,∑v:A,f u r v s:=by
   apply Finset.sum_congr rfl;intro r _
   apply Finset.sum_congr rfl;intro u _
   exact Finset.sum_comm
  _=_:=by apply Finset.sum_congr rfl;intro r _;exact Finset.sum_comm
def HbyColor{K L N:ℕ}(h:LPair K L→LPair K L→ℂ):Op K L N:=
 ∑r:CPair N,∑s:CPair N,((-1/(2*(N:ℂ)))*color r.1 r.2 s.1 s.2) • pairVertex h r s
theorem by_color{K L N:ℕ}(h:LPair K L→LPair K L→ℂ):H (N:=N) h=HbyColor h:=by
 unfold H HbyColor pairVertex Intertwiner.vertex
 rw [Fintype.sum_prod_type]
 have E(u:LPair K L)(r:CPair N):(∑v:Packet K L N,coefficient h (u,r) v • ordered (u,r) v)=
  ∑v:LPair K L,∑s:CPair N,coefficient h (u,r) (v,s) • ordered (u,r) (v,s):=Fintype.sum_prod_type _
 simp_rw [E]
 rw [swap4]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 simp only [Finset.smul_sum,smul_smul,coefficient,ordered]
 apply Finset.sum_congr rfl;intro u _
 apply Finset.sum_congr rfl;intro v _
 congr 1
 ring
theorem actual_flavor_H{K L N:ℕ}(a b:Label K L)(h:LPair K L→LPair K L→ℂ)
 (E:evenDensity h)(J:pairInvariant a b h):
 flavorE (N:=N) a b*H h=H h*flavorE a b:=by
 rw [by_color]
 unfold HbyColor
 apply LinearMap.ext;intro w
 simp only [Module.End.mul_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 have T:=LinearMap.congr_fun (true_pair_intertwining a b h E J r s) w
 change flavorE a b (pairVertex h r s w)=pairVertex h r s (flavorE a b w) at T
 rw [T]
theorem actual_SU_flavor_H{K L N:ℕ}(a b:Label K L)(h:LPair K L→LPair K L→ℂ)
 (E:evenDensity h)(J:pairInvariant a b h):
 flavorE (N:=N) a b*Hsu h=Hsu h*flavorE a b:=by
 rw [actual_SU_source]
 exact actual_flavor_H a b h E J
#print axioms true_pair_intertwining
#print axioms by_color
#print axioms actual_SU_flavor_H
end AdS5CFT4.SUSY.FullMixed
