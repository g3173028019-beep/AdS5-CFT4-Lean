import AdS5CFT4.SUSY.PhysicalWardSources

/-! Actual pair-contraction weights for half-BPS external
charges (p,p,q,q). The degree bound is min(p,q), not the
largest charge. We work on the physical null-polarization
chart previously proved realizable: each monomial is made
of the six bilinear R contractions. No complete invariant
FFT or quantum OPE is asserted here. -/
noncomputable section
namespace AdS5CFT4.SUSY.MixedWard
open AdS5CFT4.SUSY.Polarized
open AdS5CFT4.SUSY.PhysicalWard
open AdS5CFT4.Protected.StressWick

structure Edges where
 e12:ℕ
 e13:ℕ
 e14:ℕ
 e23:ℕ
 e24:ℕ
 e34:ℕ

def Balanced(e:Edges)(p q:ℕ):Prop:=
 e.e12+e.e13+e.e14=p ∧ e.e12+e.e23+e.e24=p ∧
 e.e13+e.e23+e.e34=q ∧ e.e14+e.e24+e.e34=q

theorem balanced_edges {e:Edges}{p q:ℕ}(H:Balanced e p q):
 e.e13=e.e24 ∧ e.e14=e.e23 ∧ e.e13+e.e14≤ min p q ∧
 e.e12=p-e.e13-e.e14 ∧ e.e34=q-e.e13-e.e14:=by
 rcases H with ⟨H0,H1,H2,H3⟩
 refine ⟨by omega,by omega,le_min (by omega) (by omega),by omega,by omega⟩

def makeEdges(p q i j:ℕ):Edges:=⟨p-i-j,i,j,j,i,q-i-j⟩
theorem make_balanced {p q i j:ℕ}(h:i+j≤ min p q):Balanced (makeEdges p q i j) p q:=by
 have hp:=h.trans (min_le_left p q)
 have hq:=h.trans (min_le_right p q)
 unfold Balanced makeEdges
 dsimp
 omega

def edgeValue {K:Type*}[CommRing K](e:Edges)(d12 d13 d14 d23 d24 d34:K):K:=
 d12^e.e12*d13^e.e13*d14^e.e14*d23^e.e23*d24^e.e24*d34^e.e34

def normedValue {K:Type*}[Field K](p q:ℕ)(e:Edges)(d12 d13 d14 d23 d24 d34:K):K:=
 edgeValue e d12 d13 d14 d23 d24 d34/(d12^p*d34^q)
theorem normalized_contract {K:Type*}[Field K]{p q:ℕ}{e:Edges}(H:Balanced e p q)
 {d12 d34:K}(h12:d12≠0)(h34:d34≠0)(d13 d14 d23 d24:K):
 normedValue p q e d12 d13 d14 d23 d24 d34=
 ((d13*d24)/(d12*d34))^e.e13*((d14*d23)/(d12*d34))^e.e14:=by
 obtain ⟨HI,HJ,_,_,_⟩:=balanced_edges H
 have P:e.e12+e.e13+e.e14=p:=H.1
 have Q:e.e34+e.e13+e.e14=q:=by rcases H with ⟨_,_,A,B⟩;omega
 unfold normedValue edgeValue
 rw [←HI,←HJ,←P,←Q,div_pow,div_pow]
 simp only [pow_add,mul_pow]
 field_simp [pow_ne_zero _ h12,pow_ne_zero _ h34]


theorem actual_sources {p q:ℕ}{e:Edges}(H:Balanced e p q)(a b:ℂ):
 let Y:=sources a b
 normedValue p q e (pol (Y 0) (Y 1)) (pol (Y 0) (Y 2)) (pol (Y 0) (Y 3))
   (pol (Y 1) (Y 2)) (pol (Y 1) (Y 3)) (pol (Y 2) (Y 3))=
 (a*b)^e.e13*((1-a)*(1-b))^e.e14:=by
 dsimp
 obtain ⟨Z,S,T⟩:=measured_sources a b
 have nz:pol (sources a b 0) (sources a b 1)*pol (sources a b 2) (sources a b 3)≠0:=
  Z.trans_ne (by norm_num)
 have h12:=left_ne_zero_of_mul nz
 have h34:=right_ne_zero_of_mul nz
 rw [normalized_contract H h12 h34]
 exact congrArg₂ (·*·) (congrArg (fun x:ℂ=>x^e.e13) S)
   (congrArg (fun x:ℂ=>x^e.e14) T)

/-- At 22pp only the six monomials 1,σ,τ,σ²,στ,τ²
can occur in a product of actual pairwise contractions. -/
theorem mixed_six {q:ℕ}{e:Edges}(hq:2≤q)(H:Balanced e 2 q):
 (e.e13,e.e14) ∈ ({(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)}:Finset (ℕ×ℕ)):=by
 have B: e.e13+e.e14≤2:=(balanced_edges H).2.2.1.trans (min_le_left _ _)
 simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
 omega
#print axioms balanced_edges
#print axioms normalized_contract
#print axioms actual_sources
#print axioms mixed_six
end AdS5CFT4.SUSY.MixedWard
