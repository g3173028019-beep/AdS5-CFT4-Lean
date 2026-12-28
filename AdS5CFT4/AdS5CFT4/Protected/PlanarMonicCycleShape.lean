import AdS5CFT4.Protected.CubicShortRaiseParticle
import AdS5CFT4.Protected.PlanarSingleCycle

/-! Finite partition class representatives at each fixed charge.
 Ordinary trace polynomials are truly invariant under reindexing
 the original color summation. One representative per cycle type
 therefore spans all literal traces, independently of color rank.
 The unique single-cycle class has leading Gaussian norm p. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix MvPolynomial Finset Filter
open AdS5CFT4.Protected.TraceSplit (P tr literal_cycle normalized_single leading_single)
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Protected.ColorLoops (cycles)
open AdS5CFT4.Protected.Planar (leadingCount normalized_pair leading_off_class)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace literalOperator wordExponent exponent_perm)
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)
open scoped Classical Topology ComplexConjugate

lemma literal_reindex{N p:ℕ}(s t r:TraceType p)(h:t*r=r*s):
 literalTrace (N:=N) s=literalTrace (N:=N) t:=by
 let e:Coloring N p≃Coloring N p:=
  ⟨fun u=>u∘r,fun u=>u∘r.symm,by intro u;funext i;simp,by intro u;funext i;simp⟩
 have H(u:Coloring N p):edgeWord s (e u)=edgeWord t u∘r:=by
  funext i
  have H0:=DFunLike.congr_fun h i
  change t (r i)=r (s i) at H0
  simp [edgeWord,e,H0]
 unfold literalTrace
 rw [←Equiv.sum_comp e]
 simp_rw [H,exponent_perm]

lemma literal_same_type{N p:ℕ}(s t:TraceType p)(h:s.cycleType=t.cycleType):
 literalTrace (N:=N) s=literalTrace (N:=N) t:=by
 have C:=Equiv.Perm.isConj_iff_cycleType_eq.mpr h
 obtain ⟨r,hr⟩:=isConj_iff.mp C
 have E:t*r=r*s:= (mul_inv_eq_iff_eq_mul.mp hr).symm
 exact literal_reindex s t r E

abbrev Shape(p:ℕ):=Set.range (fun s:TraceType p=>s.cycleType)
local instance(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance(p:ℕ):DecidableEq (Shape p):=Classical.decEq _
def shape{p:ℕ}(s:TraceType p):Shape p:=⟨s.cycleType,s,rfl⟩
def rep{p:ℕ}(s:Shape p):TraceType p:=Classical.choose s.property
lemma rep_type{p:ℕ}(s:Shape p):(rep s).cycleType=s.val:=Classical.choose_spec s.property
lemma rep_literal(N:ℕ){p:ℕ}(s:TraceType p):
 literalTrace (N:=N) (rep (shape s))=literalTrace (N:=N) s:=
 literal_same_type _ _ (rep_type _)

def singleShape(p:ℕ):Shape p:=shape (finRotate p)
def traceOf(N:ℕ){p:ℕ}(s:Shape p):P N:=literalTrace (rep s)
lemma traceOf_mem(N:ℕ){p:ℕ}(s:Shape p):traceOf N s∈GramHom N p:=literal_mem_gram _ _ _
lemma traceOf_single(N p:ℕ)(hp:0<p):traceOf N (singleShape p)=tr N p:=by
 rw [traceOf,singleShape,rep_literal,←literal_cycle N p hp]

lemma different_rep_type{p:ℕ}{s t:Shape p}(h:s≠t):(rep s).cycleType≠(rep t).cycleType:=by
 rw [rep_type,rep_type]
 exact fun H=>h (Subtype.ext H)

lemma distinct_single_cycles{p:ℕ}(hp:2≤p)(s:Shape p)(hs:s≠singleShape p):cycles (rep s)≠1:=by
 intro H
 have A:=normalized_pair (rep s) (finRotate p)
 have D:(rep s).cycleType≠(finRotate p).cycleType:=by
  rw [rep_type]
  exact fun E=>hs (Subtype.ext E)
 rw [leading_off_class _ _ D] at A
 simp only [Nat.cast_zero] at A
 have B:=normalized_single p hp
 have E:(fun N:ℕ=>Gaussian.inner (literalTrace (N:=N) (rep s)) (literalTrace (finRotate p))/(N:ℂ)^p)=
  fun N:ℕ=>Gaussian.inner (tr N p) (tr N p)/(N:ℂ)^p:=by
   funext N;rw [literal_single _ H,←literal_cycle N p (by omega)]
 rw [E] at A
 have Z:=tendsto_nhds_unique A B
 exact (show (p:ℂ)≠0 by exact_mod_cast (show p≠0 by omega)) Z.symm

lemma traceOf_multi(N:ℕ){p:ℕ}(hp:2≤p)(s:Shape p)(hs:s≠singleShape p):
 traceOf N s∈multiSpan N p:=by
 apply Submodule.subset_span
 refine ⟨orbitList (rep s),orbitList_pos _,orbitList_sum _,?_,?_⟩
 · rw [orbitList_length]
   have H:=distinct_single_cycles hp s hs
   have E:=positive_cycles (rep s) (by omega:0<p)
   omega
 · exact (orbitList_product (rep s)).symm

lemma all_shapes_separate(N p:ℕ)(F:GramHom N p)(h:∀s:Shape p,Gaussian.inner (traceOf N s) F.val=0):F.val=0:=by
 obtain ⟨a,ha⟩:=F.property
 have E:Gaussian.inner F.val F.val=0:=by
  change literalOperator (N:=N) a=F.val at ha
  conv_lhs => arg 1;rw [←ha]
  unfold literalOperator
  rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sum_left]
  apply sum_eq_zero;intro s hs
  rw [smul_eq_C_mul,AdS5CFT4.Protected.WickReal.Frame.inner_scalarL,←rep_literal N s]
  change conj (a s)*Gaussian.inner (traceOf N (shape s)) F.val=0
  rw [h,mul_zero]
 exact (Gaussian.inner_self_zero_iff _).mp E

#print axioms literal_reindex
#print axioms traceOf_multi
#print axioms all_shapes_separate
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
