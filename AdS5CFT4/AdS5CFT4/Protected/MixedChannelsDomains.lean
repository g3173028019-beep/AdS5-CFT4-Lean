import AdS5CFT4.Protected.MixedEqualPairSpinMellin
import AdS5CFT4.Protected.UnequalMixedPhysicalStrip

/-! Convergence domains for the three separate *real* Mellin
transforms. For an actual 22pp amplitude the first pole positions
are 2,p,p in S,T,U. The rigorous positive-gamma strip for each
separate graph is nonempty, but there is no simultaneous strict
real pole-side strip. This is why the full rational expression must
be assembled by continuation of individual meromorphic representatives
rather than an unjustified common-domain real Mellin integral.
This is not a nonexistence statement for the physical correlator. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
structure Mandelstam where
 n:ℕ
 S:ℝ
 T:ℝ
 U:ℝ
 sum:S+T+U=2*(n:ℝ)+8
namespace Mandelstam
def p(q:Mandelstam):ℝ:=(q.n:ℝ)+2
def sDomain(q:Mandelstam):Prop:=q.S<2 ∧ q.T<q.p+2 ∧ q.U<q.p+2
def tDomain(q:Mandelstam):Prop:=q.T<q.p ∧ q.S<4 ∧ q.U<q.p+2
def uDomain(q:Mandelstam):Prop:=q.U<q.p ∧ q.S<4 ∧ q.T<q.p+2

theorem no_common_strict_strip(q:Mandelstam):¬(q.sDomain∧q.tDomain∧q.uDomain):=by
 rintro ⟨hs,ht,hu⟩;unfold sDomain at hs;unfold tDomain at ht;unfold uDomain at hu
 have S:=hs.1;have T:=ht.1;have U:=hu.1
 unfold p at T U
 linarith [q.sum]

def pair22(q:Mandelstam)(h:q.sDomain):Pair22.Strip where
 p:=q.p
 hp:=by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) q.n]
 S:=q.S
 T:=q.T
 U:=q.U
 hs:=h.1
 ht:=h.2.1
 hu:=h.2.2
 sum:=by unfold p;linarith [q.sum]

def pair2pT(q:Mandelstam)(h:q.tDomain):Mixed.PhysicalStrip where
 n:=q.n
 s:=q.T
 t:=q.S
 u:=q.U
 hs:=h.1
 ht:=h.2.1
 hu:=by have E:=h.2.2;unfold p at E;linarith
 total:=by linarith [q.sum]
def pair2pU(q:Mandelstam)(h:q.uDomain):Mixed.PhysicalStrip where
 n:=q.n
 s:=q.U
 t:=q.S
 u:=q.T
 hs:=h.1
 ht:=h.2.1
 hu:=by have E:=h.2.2;unfold p at E;linarith
 total:=by linarith [q.sum]

def witnessS(n:ℕ):Mandelstam:=⟨n,1,(n:ℝ)+7/2,(n:ℝ)+7/2,by ring⟩
def witnessT(n:ℕ):Mandelstam:=⟨n,7/2,(n:ℝ)+1,(n:ℝ)+7/2,by ring⟩
def witnessU(n:ℕ):Mandelstam:=⟨n,7/2,(n:ℝ)+7/2,(n:ℝ)+1,by ring⟩
theorem s_nonempty(n:ℕ):(witnessS n).sDomain:=by unfold sDomain witnessS p;dsimp only;exact ⟨by norm_num,by linarith,by linarith⟩
theorem t_nonempty(n:ℕ):(witnessT n).tDomain:=by unfold tDomain witnessT p;dsimp only;exact ⟨by linarith,by norm_num,by linarith⟩
theorem u_nonempty(n:ℕ):(witnessU n).uDomain:=by unfold uDomain witnessU p;dsimp only;exact ⟨by linarith,by norm_num,by linarith⟩
#print axioms no_common_strict_strip
#print axioms s_nonempty
#print axioms t_nonempty
#print axioms u_nonempty
end Mandelstam
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
