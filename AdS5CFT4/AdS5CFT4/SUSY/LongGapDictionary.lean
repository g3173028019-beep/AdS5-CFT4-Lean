import AdS5CFT4.SUSY.LongGapNorm

/-! The two independent actual SU(4) Dynkin-weight unitarity
walls, including the +2 gap from the first/second descendant
norm. This strengthens UnitaryWalls' earlier root-positivity
result. It is a necessary condition on supplied radial unitary
highest-weight representations, not a classification or
construction of all interacting representations. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}(R:Rep side V)
def wallLevel(side:Bool)(a b c:ℕ):ℝ:=if side then westLevel a b c else eastLevel a b c

def weights(v:V)(a b c:ℕ):Prop:=
 R.op BPS.h0 v=(a:ℂ) • v ∧ R.op BPS.h1 v=(b:ℂ) • v ∧ R.op BPS.h2 v=(c:ℂ) • v

theorem wall_read {v:V}{a b c:ℕ}(w:weights R v a b c)(center:R.op (1:SMat)=0):
 R.op (RW side) v=((wallLevel side a b c):ℂ) • v:=by
 cases side <;>simp [RW,wallLevel] <;> simp only [westCartan,eastCartan,map_smul,map_add,map_sub,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,w.1,w.2.1,w.2.2,center,
    LinearMap.zero_apply,add_zero,sub_zero,westLevel,eastLevel] <;> push_cast <;> module
theorem mean_read {v:V}{a b c:ℕ}{Δ:ℝ}
 (w:weights R v a b c)(center:R.op (1:SMat)=0)(en:R.op energy v=(Δ:ℂ) • v):
 R.op (kappa side) v=(((Δ-wallLevel side a b c)/2:ℝ):ℂ) • v:=by
 rw [kappa_wall,map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,en,wall_read R w center]
 push_cast;module

theorem actual_primary {v:V}{a b c:ℕ}{Δ j:ℝ}
 (w:weights R v a b c)(center:R.op (1:SMat)=0)(en:R.op energy v=(Δ:ℂ) • v)
 (spinRead:R.op (spin side) v=(j:ℂ) • v)(s0:S R 0 v=0)(s1:S R 1 v=0)(top:J R v=0):
 Primary R v ((Δ-wallLevel side a b c)/2) j:=
 primary_of_weights R v _ _ s0 s1 top (mean_read R w center en) spinRead

/-- A nonzero highest state is either the spin-zero BPS branch or
lies beyond the genuine long/semishort descendant unitarity gap. -/
theorem actual_gap {v:V}{a b c:ℕ}{Δ j:ℝ}
 (w:weights R v a b c)(center:R.op (1:SMat)=0)(en:R.op energy v=(Δ:ℂ) • v)
 (spinRead:R.op (spin side) v=(j:ℂ) • v)(s0:S R 0 v=0)(s1:S R 1 v=0)(top:J R v=0)
 (hv:v≠0)(hj:0≤j):
 (j=0∧Δ=wallLevel side a b c∧Q R 0 v=0∧Q R 1 v=0) ∨
  2+2*j+wallLevel side a b c≤Δ:=by
 have p:=actual_primary R w center en spinRead s0 s1 top
 by_cases h:j=0
 · rcases scalar_gap p hv h with z|g
   · exact Or.inl ⟨h,by linarith,(scalar_bps_iff p hv h).mp z⟩
   · exact Or.inr (by linarith)
 · exact Or.inr (by have G:=spinning_gap p hv (lt_of_le_of_ne hj (Ne.symm h));linarith)

/-- A genuine long highest state has no first-level BPS
annihilation in either orientation. The two separately derived
walls give the standard simultaneous lower bound. -/
theorem joint_long {v:V}{a b c:ℕ}{Δ je jw:ℝ}
 (E:Rep false V)(W:Rep true V)
 (e:weights E v a b c)(w:weights W v a b c)
 (ce:E.op (1:SMat)=0)(cw:W.op (1:SMat)=0)
 (ee:E.op energy v=(Δ:ℂ) • v)(ew:W.op energy v=(Δ:ℂ) • v)
 (jeh:E.op (spin false) v=(je:ℂ) • v)(jwh:W.op (spin true) v=(jw:ℂ) • v)
 (se0:S E 0 v=0)(se1:S E 1 v=0)(te:J E v=0)
 (sw0:S W 0 v=0)(sw1:S W 1 v=0)(tw:J W v=0)
 (ne:¬(Q E 0 v=0∧Q E 1 v=0))(nw:¬(Q W 0 v=0∧Q W 1 v=0))
 (hv:v≠0)(hje:0≤je)(hjw:0≤jw):
 max (2+2*je+eastLevel a b c) (2+2*jw+westLevel a b c)≤Δ:=by
 apply max_le
 · rcases actual_gap E e ce ee jeh se0 se1 te hv hje with g|g
   · exact False.elim (ne g.2.2)
   · exact g
 · rcases actual_gap W w cw ew jwh sw0 sw1 tw hv hjw with g|g
   · exact False.elim (nw g.2.2)
   · exact g

#print axioms actual_gap
#print axioms joint_long
end AdS5CFT4.SUSY.Super.Gap
