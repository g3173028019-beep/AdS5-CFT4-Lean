import AdS5CFT4.Protected.UnequalFourMellin

/-! Each actual marked pair raises two external dimensions by one.
The exact six-slot row constraints of the real Mellin strip determine
which Gamma argument shifts: the marked edge alone. Distinct edges
with coincident numerical δ are kept distinct (in particular the
BC/AE pair for unequal-charge vector and tensor exchange). -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real

inductive Edge where | ab | ac | ae | bc | be | ce deriving DecidableEq
namespace Edge

def incA:Edge→ℝ|.ab=>1|.ac=>1|.ae=>1|_=>0
def incB:Edge→ℝ|.ab=>1|.bc=>1|.be=>1|_=>0
def incC:Edge→ℝ|.ac=>1|.bc=>1|.ce=>1|_=>0
def incE:Edge→ℝ|.ae=>1|.be=>1|.ce=>1|_=>0
def mark(e f:Edge):ℝ:=if e=f then 1 else 0
lemma nonneg(e f:Edge):0≤mark e f:=by unfold mark;split_ifs <;>norm_num
end Edge

def raised(w:Weights)(e:Edge):Weights where
 a:=w.a+e.incA
 b:=w.b+e.incB
 c:=w.c+e.incC
 e:=w.e+e.incE
 ha:=by cases e <;>simp [Edge.incA] <;>linarith [w.ha]
 hb:=by cases e <;>simp [Edge.incB] <;>linarith [w.hb]
 hc:=by cases e <;>simp [Edge.incC] <;>linarith [w.hc]
 he:=by cases e <;>simp [Edge.incE] <;>linarith [w.he]
 tsum:=by cases e <;>simp [Edge.incA,Edge.incB,Edge.incC,Edge.incE] <;>linarith [w.tsum]
lemma raised_D(w:Weights)(e:Edge):(raised w e).D=w.D+1:=by
 cases e <;>simp [Weights.D,raised,Edge.incA,Edge.incB,Edge.incC,Edge.incE] <;>ring

def delta(b:RealStrip):Edge→ℝ
 | .ab=>b.h
 | .ac=>b.l
 | .ae=>b.t
 | .bc=>b.j
 | .be=>b.s
 | .ce=>b.k
lemma delta_pos(b:RealStrip)(e:Edge):0<delta b e:=by
 cases e
 · exact b.h_pos
 · exact b.l_pos
 · exact b.ht
 · exact b.j_pos
 · exact b.hs
 · exact b.k_pos

def riseS(b:RealStrip)(e:Edge):ℝ:=b.s+e.mark .be
def riseT(b:RealStrip)(e:Edge):ℝ:=b.t+e.mark .ae
lemma rise_K(b:RealStrip)(e:Edge):(raised b.w e).e-riseS b e-riseT b e=b.k+e.mark .ce:=by
 cases e <;>simp [raised,riseS,riseT,RealStrip.k,Edge.incE,Edge.mark] <;>ring
lemma rise_H(b:RealStrip)(e:Edge):(raised b.w e).D-(raised b.w e).c-riseS b e-riseT b e=b.h+e.mark .ab:=by
 rw [raised_D];cases e <;>simp [raised,riseS,riseT,RealStrip.h,Edge.incC,Edge.mark] <;>ring
lemma rise_J(b:RealStrip)(e:Edge):(raised b.w e).b+(raised b.w e).c-(raised b.w e).D+riseT b e=b.j+e.mark .bc:=by
 rw [raised_D];cases e <;>simp [raised,riseT,RealStrip.j,Edge.incB,Edge.incC,Edge.mark] <;>ring
lemma rise_L(b:RealStrip)(e:Edge):(raised b.w e).D-(raised b.w e).e-(raised b.w e).b+riseS b e=b.l+e.mark .ac:=by
 rw [raised_D];cases e <;>simp [raised,riseS,RealStrip.l,Edge.incE,Edge.incB,Edge.mark] <;>ring

def rise(b:RealStrip)(e:Edge):RealStrip where
 w:=raised b.w e
 s:=riseS b e
 t:=riseT b e
 hs:=add_pos_of_pos_of_nonneg b.hs (Edge.nonneg e .be)
 ht:=add_pos_of_pos_of_nonneg b.ht (Edge.nonneg e .ae)
 hk:=by rw [rise_K];exact add_pos_of_pos_of_nonneg b.k_pos (Edge.nonneg e .ce)
 hh:=by rw [rise_H];exact add_pos_of_pos_of_nonneg b.h_pos (Edge.nonneg e .ab)
 hj:=by rw [rise_J];exact add_pos_of_pos_of_nonneg b.j_pos (Edge.nonneg e .bc)
 hl:=by rw [rise_L];exact add_pos_of_pos_of_nonneg b.l_pos (Edge.nonneg e .ac)

theorem exact_marked_slot(b:RealStrip)(e f:Edge):delta (rise b e) f=delta b f+e.mark f:=by
 cases f
 · exact rise_H b e
 · exact rise_L b e
 · rfl
 · exact rise_J b e
 · rfl
 · exact rise_K b e

theorem actual_gamma_raised(b:RealStrip)(e:Edge):gammaSix (rise b e)=gammaSix b*delta b e:=by
 have S:=exact_marked_slot b e .be
 have T:=exact_marked_slot b e .ae
 have K:=exact_marked_slot b e .ce
 have H:=exact_marked_slot b e .ab
 have J:=exact_marked_slot b e .bc
 have L:=exact_marked_slot b e .ac
 change (rise b e).s=b.s+e.mark .be at S
 change (rise b e).t=b.t+e.mark .ae at T
 change (rise b e).k=b.k+e.mark .ce at K
 change (rise b e).h=b.h+e.mark .ab at H
 change (rise b e).j=b.j+e.mark .bc at J
 change (rise b e).l=b.l+e.mark .ac at L
 unfold gammaSix;rw [S,T,K,H,J,L]
 have E:=Gamma_add_one (delta_pos b e).ne'
 cases e <;>simp [Edge.mark,delta] at E ⊢ <;>rw [E] <;>ring

theorem actual_double_gamma(b:RealStrip)(e f:Edge):gammaSix (rise (rise b e) f)=gammaSix b*delta b e*(delta b f+e.mark f):=by
 rw [actual_gamma_raised,actual_gamma_raised,exact_marked_slot]

theorem actual_relative_gamma(b:RealStrip)(ex mark:Edge):
 gammaSix (rise b mark)/gammaSix (rise b ex)=delta b mark/delta b ex:=by
 rw [actual_gamma_raised,actual_gamma_raised]
 field_simp [(gammaSix_pos b).ne',(delta_pos b ex).ne']
#print axioms exact_marked_slot
#print axioms actual_gamma_raised
#print axioms actual_double_gamma
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
