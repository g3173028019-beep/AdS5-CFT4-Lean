import AdS5CFT4.Protected.SO6SingletSmallRankResolved
import Mathlib.Topology.Order.IntermediateValue
/-! At rank two the two actual source weights are rational;
rank three has three distinct genuine real poles and no
spurious zero-norm mode. No fitted numerical roots. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Matrix Finset Set Filter
open scoped Topology

theorem rank2_partial_fraction(t:ℝ)(h:P2 t≠0):
 (11*t-167)/(11*P2 t)=(9/209:ℝ)/(t-16)+(200/209:ℝ)/(t+3):=by
 unfold P2 at h ⊢
 have A: t-16≠0:=fun E=>h (by rw [E,zero_mul])
 have B: t+3≠0:=fun E=>h (by rw [E,mul_zero])
 field_simp [A,B];ring

/-- The true small-rank three roots, with rational disjoint
brackets narrow enough to identify the physical signs. -/
theorem three_roots:
 ∃ a b c:ℝ, a∈Ioo (-2:ℝ) (-1) ∧ b∈Ioo (69/10:ℝ) 7 ∧
 c∈Ioo (143/10:ℝ) 15 ∧ P3 a=0 ∧ P3 b=0 ∧ P3 c=0:=by
 have H:Continuous P3:=by unfold P3;fun_prop
 have I(x y:ℝ)(xy:x≤y)(hx:P3 x<0)(hy:0<P3 y):
     ∃r∈Ioo x y,P3 r=0:=by
   obtain ⟨r,hr,he⟩:=intermediate_value_Icc xy H.continuousOn
     (show (0:ℝ)∈Icc (P3 x) (P3 y) from ⟨hx.le,hy.le⟩)
   refine ⟨r,⟨?_,?_⟩,he⟩
   · by_contra! J;have E:r=x:=le_antisymm J hr.1
     rw [E] at he;linarith
   · by_contra! J;have E:r=y:=le_antisymm hr.2 J
     rw [E] at he;linarith
 have J(x y:ℝ)(xy:x≤y)(hx:0<P3 x)(hy:P3 y<0):
     ∃r∈Ioo x y,P3 r=0:=by
   obtain ⟨r,hr,he⟩:=intermediate_value_Icc' xy H.continuousOn
     (show (0:ℝ)∈Icc (P3 y) (P3 x) from ⟨hy.le,hx.le⟩)
   refine ⟨r,⟨?_,?_⟩,he⟩
   · by_contra! K;have E:r=x:=le_antisymm K hr.1
     rw [E] at he;linarith
   · by_contra! K;have E:r=y:=le_antisymm hr.2 K
     rw [E] at he;linarith
 obtain ⟨a,ha,ea⟩:=I (-2) (-1) (by norm_num) (by norm_num [P3]) (by norm_num [P3])
 obtain ⟨b,hb,eb⟩:=J (69/10) 7 (by norm_num) (by norm_num [P3]) (by norm_num [P3])
 obtain ⟨c,hc,ec⟩:=I (143/10) 15 (by norm_num) (by norm_num [P3]) (by norm_num [P3])
 exact ⟨a,b,c,ha,hb,hc,ea,eb,ec⟩

def Q(t a:ℝ):ℝ:=t^2+a*t+a^2-59/3*(t+a)+196/3
lemma difference(t a:ℝ):P3 t-P3 a=(t-a)*Q t a:=by unfold P3 Q;ring
lemma differenceQ(t a b:ℝ):Q t a-Q b a=(t-b)*(t+b+a-59/3):=by unfold Q;ring

theorem actual_factor(a b c:ℝ)(ha:P3 a=0)(hb:P3 b=0)(hc:P3 c=0)
 (ab:a≠b)(ac:a≠c)(bc:b≠c)(t:ℝ):
 P3 t=(t-a)*(t-b)*(t-c):=by
 have E:=difference b a
 rw [ha,hb,sub_zero] at E
 have B:Q b a=0:=(mul_eq_zero.mp E.symm).resolve_left (sub_ne_zero.mpr ab.symm)
 have F:=difference c a
 rw [ha,hc,sub_zero] at F
 have C:Q c a=0:=(mul_eq_zero.mp F.symm).resolve_left (sub_ne_zero.mpr ac.symm)
 have G:=differenceQ c a b
 rw [C,B,sub_zero] at G
 have D:c+b+a-59/3=0:=(mul_eq_zero.mp G.symm).resolve_left (sub_ne_zero.mpr bc.symm)
 have T:=difference t a
 rw [ha,sub_zero] at T
 have S:=differenceQ t a b
 rw [B,sub_zero] at S
 rw [T,S]
 have R:t+b+a-59/3=t-c:=by linarith
 rw [R];ring

theorem exactly_three(a b c:ℝ)(ha:P3 a=0)(hb:P3 b=0)(hc:P3 c=0)
 (ab:a≠b)(ac:a≠c)(bc:b≠c)(t:ℝ):
 P3 t=0↔t=a∨t=b∨t=c:=by
 rw [actual_factor a b c ha hb hc ab ac bc,mul_eq_zero,mul_eq_zero]
 simp only [sub_eq_zero]
 tauto

#print axioms rank2_partial_fraction
#print axioms three_roots
#print axioms exactly_three
end AdS5CFT4.Protected.SixSinglet.SmallRank
