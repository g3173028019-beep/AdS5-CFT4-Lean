import AdS5CFT4.SUSY.SingletonIndexMono
/-! For each actual pair of dotted derivative occupations, measure
the finite signed sum of all physical harmonic exterior labels.
The degree-three fermion tower excludes the single (0,0) occupation
by nonnegative oscillator occupancy, giving the actual Weyl relation
rather than inserting an extra subtraction by hand. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
open AdS5CFT4.SUSY
def allowedExt:Finset (Finset (Fin 4)):=(Finset.univ.erase 0).powerset
lemma allowedExt_iff(s:Finset (Fin 4)):s∈allowedExt ↔ 0∉s:=by simp [allowedExt,Finset.subset_iff]
lemma allowedExt_read:allowedExt={∅,{1},{2},{3},{1,2},{1,3},{2,3},{1,2,3}}:=by decide
lemma ext_sum(f:Finset (Fin 4)→ℂ):
 (∑s∈allowedExt,f s)=f ∅+f {1}+f {2}+f {3}+f {1,2}+f {1,3}+f {2,3}+f {1,2,3}:=by
 rw [allowedExt_read]
 repeat rw [Finset.sum_insert (by decide)]
 simp
 abel
def packet(x y:ℂ)(u:Fin 3→ℂ)(n m:ℕ):ℂ:=
 ∑s∈allowedExt,if s.card≤n+m+2 then (-1:ℂ)^s.card*occMono x y u (paramOcc s n m,s) else 0
def stemPacket(x y:ℂ)(u:Fin 3→ℂ)(n m:ℕ):ℂ:=
 ∑s∈allowedExt,if s.card≤n+m+2 then (-1:ℂ)^s.card*stemMono x y u s else 0
theorem packet_factor(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(n m:ℕ):
 packet x y u n m=(x^2)^n*(y^2)^m*stemPacket x y u n m:=by
 unfold packet stemPacket
 rw [Finset.mul_sum]
 apply sum_congr rfl;intro s hs
 by_cases H:s.card≤n+m+2
 · rw [if_pos H,if_pos H,actual_param_mono x y hx hy u s n m H];ring
 · simp [H]
def stemConstant(x y:ℂ)(u:Fin 3→ℂ):ℂ:=
 x^2*y^2+(∑i:Fin 3,u i^2)-(∑i:Fin 3,OneLetter.pair u i^2)
theorem stem_packet(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(hu:∀i,u i≠0)
 (bal:u 0*u 1*u 2=x*y)(n m:ℕ):
 stemPacket x y u n m=stemConstant x y u-(if n+m=0 then 0 else 1):=by
 have A1:stemMono x y u {1}=OneLetter.pair u 0^2:=stem_single x y u hu bal 0
 have A2:stemMono x y u {2}=OneLetter.pair u 1^2:=stem_single x y u hu bal 1
 have A3:stemMono x y u {3}=OneLetter.pair u 2^2:=stem_single x y u hu bal 2
 have B12:stemMono x y u {1,2}=u 2^2:=by
  have H:twoExt 2={1,2}:=by decide
  simpa only [H] using stem_pair x y u 2
 have B13:stemMono x y u {1,3}=u 1^2:=by
  have H:twoExt 1={1,3}:=by decide
  simpa only [H] using stem_pair x y u 1
 have B23:stemMono x y u {2,3}=u 0^2:=by
  have H:twoExt 0={2,3}:=by decide
  simpa only [H] using stem_pair x y u 0
 have C:stemMono x y u {1,2,3}=1:=stem_full x y hx hy u bal
 unfold stemPacket stemConstant
 rw [ext_sum]
 have H1:1≤n+m+2:=by omega
 have H2:2≤n+m+2:=by omega
 have H3:3≤n+m+2 ↔ n+m≠0:=by omega
 norm_num [stem_empty,A1,A2,A3,B12,B13,B23,C,
  Finset.card_insert_of_notMem,H1,H2,H3,Fin.sum_univ_three]
 by_cases Hn:n=0 <;>by_cases Hm:m=0 <;>simp [Hn,Hm] <;>ring
#print axioms allowedExt_iff
#print axioms packet_factor
#print axioms stem_packet
end AdS5CFT4.SUSY.Singleton.IndexDifferential
