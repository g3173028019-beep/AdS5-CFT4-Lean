import AdS5CFT4.Protected.PlanarGenusReal
import AdS5CFT4.Protected.DoubleTraceCycles

/-! A single loop-defect cut of a genuine single cycle can only
 lead to a double trace. A transposition reconnects at two points:
 every resulting orbit contains one of those two endpoints,
 proved using the transitivity of the original cycle and actual
 permutation action, not a topological diagram slogan. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Equiv Finset Matrix
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Protected.ColorLoops (cycles Orbits loopPerm)
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open scoped Classical
local instance genusCutFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance genusCutEq(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

lemma cycles_conj_le{p:ℕ}(s t r:TraceType p)(h:t=r*s*r⁻¹):cycles t≤cycles s:=by
 let f:Orbits s→Orbits t:=Quotient.map r (by
  intro x y H
  change s.SameCycle x y at H
  change t.SameCycle (r x) (r y)
  rw [h,Equiv.Perm.sameCycle_conj]
  simpa using H)
 have H:Function.Surjective f:=by
  intro y
  obtain ⟨i,rfl⟩:=orbit_surj t y
  exact ⟨orbitOf s (r.symm i),by change orbitOf t (r (r.symm i))=orbitOf t i;simp⟩
 exact Fintype.card_le_of_surjective f H

lemma true_single_transitive(p:ℕ)(hp:2≤p)(x y:Fin p):(rep (singleShape p)).SameCycle x y:=by
 let s:=rep (singleShape p)
 have C:s.cycleType={p}:=by
  change (rep (singleShape p)).cycleType={p}
  rw [rep_type]
  exact cycleType_finRotate_of_le hp
 have E:s.IsCycle:=Equiv.Perm.card_cycleType_eq_one.mp (by rw [C];simp)
 have K:s.supportFinset=univ:=by
  apply (Finset.card_eq_iff_eq_univ _).mp
  rw [←Equiv.Perm.sum_cycleType,C]
  simp
 have M(i:Fin p):s i≠i:=Equiv.Perm.mem_supportFinset_iff.mp (by rw [K];simp)
 exact E.sameCycle (M x) (M y)

theorem swap_full_cycle_at_most_two{p:ℕ}(s:TraceType p)(hs:∀x y:Fin p,s.SameCycle x y)(a b:Fin p)(hab:a≠b):
 cycles (Equiv.swap a b*s)≤2:=by
 let u:=Equiv.swap a b*s
 have cover(x:Fin p):u.SameCycle x a∨u.SameCycle x b:=by
  by_contra H
  push_neg at H
  have closed(y:Fin p)(hy:u.SameCycle x y):u.SameCycle x (s y):=by
   by_cases A:s y=a
   · have E:u y=b:=by change Equiv.swap a b (s y)=b;rw [A,Equiv.swap_apply_left]
     exact (H.2 (E ▸ hy.apply_right)).elim
   · by_cases B:s y=b
     · have E:u y=a:=by change Equiv.swap a b (s y)=a;rw [B,Equiv.swap_apply_right]
       exact (H.1 (E ▸ hy.apply_right)).elim
     · have E:u y=s y:=by change Equiv.swap a b (s y)=s y;rw [Equiv.swap_apply_of_ne_of_ne A B]
       rw [←E];exact hy.apply_right
  have iter(n:ℕ):u.SameCycle x ((s^n) x):=by
   induction n with
   | zero=>rw [pow_zero,Equiv.Perm.one_apply]
   | succ n IH=>rw [pow_succ',Equiv.Perm.mul_apply];exact closed _ IH
  obtain ⟨n,hn⟩:=(hs x a).exists_nat_pow_eq
  exact H.1 (hn ▸ iter n)
 let f:Fin 2→Orbits u:=![orbitOf u a,orbitOf u b]
 have H:Function.Surjective f:=by
  intro y
  obtain ⟨x,rfl⟩:=orbit_surj u y
  rcases cover x with E|E
  · exact ⟨0,Quotient.sound E.symm⟩
  · exact ⟨1,Quotient.sound E.symm⟩
 exact Fintype.card_le_of_surjective f H

lemma first_defect_double{p:ℕ}(hp:2≤p)(i:Shape p)(hi:i≠singleShape p)(r:TraceType p)
 (h:loopDefect (rep (singleShape p)) (rep i) r=1):cycles (rep i)=2:=by
 let s:=rep (singleShape p)
 let t:=rep i
 obtain ⟨a,b,hab,E⟩:=defect_one_swap (loopPerm s t r) h
 have X:t=r*(Equiv.swap a b*s)*r⁻¹:=by
  calc t=r*(loopPerm s t r)*s*r⁻¹:=by unfold loopPerm;group
      _=_:=by rw [E];group

 have K:=cycles_conj_le (Equiv.swap a b*s) t r X
 have L:=swap_full_cycle_at_most_two s (true_single_transitive p hp) a b hab
 have R:=distinct_single_cycles hp i hi
 have P:=positive_cycles t (by omega:0<p)
 change cycles t=2
 change cycles t≠1 at R
 omega

theorem first_coeff_nondouble_zero(p:ℕ)(hp:2≤p)(i:Shape p)(hi:i≠singleShape p)(H:cycles (rep i)≠2):
 realCoeff (k:=1) (singleShape p) i=0:=by
 unfold realCoeff loopCoeff
 have E(r:TraceType p):loopDefect (rep (singleShape p)) (rep i) r≠1:=fun h=>H (first_defect_double hp i hi r h)
 simp_rw [if_neg (E _),sum_const_zero,Complex.zero_re]

#print axioms swap_full_cycle_at_most_two
#print axioms first_defect_double
#print axioms first_coeff_nondouble_zero
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
