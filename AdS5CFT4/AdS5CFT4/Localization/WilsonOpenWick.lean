import AdS5CFT4.Protected.AdjointGaussian
import AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits

/-! Minimal import extraction of the exact FlavorWickWords real measured sewing (same original Gaussian), to avoid its unrelated old trace-localization closure. The original measured Wick sewing applies to any finite
joint flavor/color label, with literal monomials and repeated
coordinates. This keeps the actual Gaussian integral in mixed
nonextremal holomorphic/antiholomorphic vertices; no assumption
that every color index is distinct or that only planar graphs
survive. -/
noncomputable section
namespace AdS5CFT4.Localization.WilsonOpenWick
open MvPolynomial Finset MeasureTheory AdS5CFT4.Protected
open AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits (bag actual_Weyl_orbit_iff)
open scoped Classical ComplexConjugate
variable {κ:Type*}[Fintype κ] {n:ℕ}

def exponents(f:Fin n→κ):κ→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun e=>Multiset.count e (bag f).val)
lemma exp_apply(f:Fin n→κ)(e:κ):exponents f e=Multiset.count e (bag f).val:=rfl
lemma exp_iff(f g:Fin n→κ):exponents f=exponents g↔bag f=bag g:=by
 constructor
 · intro h;apply Subtype.ext;apply Multiset.ext.mpr;intro e
   exact congrArg (fun d:κ→₀ℕ=>d e) h
 · intro h;apply Finsupp.ext;intro e;rw [exp_apply,exp_apply,h]
lemma exp_perm(f:Fin n→κ)(p:Equiv.Perm (Fin n)):exponents (f∘p)=exponents f:=
 (exp_iff _ _).mpr ((actual_Weyl_orbit_iff _ _).mpr ⟨p,rfl⟩)

def sew(f g:Fin n→κ):ℕ:=∑p:Equiv.Perm (Fin n),if f∘p=g then 1 else 0

lemma sew_perm(f g:Fin n→κ)(p:Equiv.Perm (Fin n)):sew (f∘p) g=sew f g:=by
 unfold sew
 let E:Equiv.Perm (Fin n)≃Equiv.Perm (Fin n):=Equiv.mulLeft p
 conv_rhs=>rw [←Equiv.sum_comp E]
 apply sum_congr rfl;intro q hq;rfl

lemma sew_inventory(f g:Fin n→κ):sew f g=if exponents f=exponents g then sew g g else 0:=by
 by_cases H:exponents f=exponents g
 · rw [if_pos H]
   obtain ⟨p,rfl⟩:=(actual_Weyl_orbit_iff f g).mp ((exp_iff f g).mp H)
   exact sew_perm g g p
 · rw [if_neg H]
   unfold sew
   apply sum_eq_zero
   intro p hp
   have Z:f∘p≠g:=by intro E;exact H ((exp_perm f p).symm.trans (congrArg exponents E))
   simp [Z]

private def fibers(f:Fin n→κ):
 {p:Equiv.Perm (Fin n)//f∘p=f}≃(∀e:κ,Equiv.Perm {i:Fin n//f i=e}) where
 toFun p e:=p.val.subtypeEquiv (fun i=>by
  change f i=e↔f (p.val i)=e
  rw [show f (p.val i)=f i from congrFun p.property i])
 invFun g:=⟨Equiv.ofFiberEquiv g,funext (Equiv.ofFiberEquiv_map g)⟩
 left_inv p:=Subtype.ext (by ext i;rfl)
 right_inv g:=by funext e;ext ⟨i,hi⟩;subst e;rfl

lemma fiber_exp(f:Fin n→κ)(e:κ):Fintype.card {i:Fin n//f i=e}=exponents f e:=by
 simp [Fintype.card_subtype,exp_apply,bag,List.count_ofFn]

lemma sew_factorial(f:Fin n→κ):sew f f=Gaussian.multiplicity (exponents f):=by
 calc _=Fintype.card {p:Equiv.Perm (Fin n)//f∘p=f}:=by simp [sew,Fintype.card_subtype]
      _=Fintype.card (∀e:κ,Equiv.Perm {i:Fin n//f i=e}):=Fintype.card_congr (fibers f)
      _=_:=by simp [Fintype.card_pi,Fintype.card_perm,fiber_exp,Gaussian.multiplicity]

lemma actual_wave(f:Fin n→κ)(X:κ→ℂ):Gaussian.wave (exponents f) X=∏i:Fin n,X (f i):=by
 unfold Gaussian.wave
 rw [←Fintype.prod_fiberwise' f X]
 apply prod_congr rfl
 intro e he
 rw [Finset.prod_const,Finset.card_univ,fiber_exp]

/-- No formal Wick postulate: this is the actual product Gaussian
integral of the two measured color/flavor words. -/
theorem actual_sewing(f g:Fin n→κ):
 (∫X,conj (∏i:Fin n,X (g i))*(∏i:Fin n,X (f i)) ∂Gaussian.ensemble κ)=(sew f g:ℂ):=by
 simp_rw [←actual_wave]
 rw [Gaussian.wave_moment,sew_inventory]
 by_cases H:exponents f=exponents g
 · simp [H,sew_factorial]
 · simp [H,Ne.symm H]

lemma actual_L1(f g:Fin n→κ):
 Integrable (fun X=>conj (∏i:Fin n,X (g i))*(∏i:Fin n,X (f i))) (Gaussian.ensemble κ):=by
 simp_rw [←actual_wave];exact Gaussian.integrable_wave _ _

#print axioms actual_sewing
#print axioms actual_L1
end AdS5CFT4.Localization.WilsonOpenWick
