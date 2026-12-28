import AdS5CFT4.Protected.ChargeThreeMassiveVectorBoundary
import AdS5CFT4.Protected.ChargeThreeVectorVertex

/-! A different physical AdS₅ spin-one exchange: the second vertex
pairs the explicit sourced Δ5 Proca solution against the actual
equal-weight pp scalar current. The single marked-contact family
is obtained pointwise from that solution, not by altering a residue
of the massless Mellin amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector.Massive
open Real MeasureTheory Set Mellin Finset
open Witten.VectorExchange Witten.VectorExchange.Three
open Witten.VectorExchange.Three.Massive (potential5)
open Witten.Graviton.EqualPair (currentP trueVector)
open Witten.Graviton.MixedTensor (pval)

def density5(n:ℕ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*inner5
 (currentP (n+1) (coord 0 c) (coord 0 e) (coord X.1 X.2)) (potential5 (coord 0 a) (coord 0 b) (coord X.1 X.2))

theorem massive_density(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 density5 n a b c e X=(dist a b^2)⁻¹*(terms n).bulks (low2 n) a b c e X:=by
 have Q:density5 n a b c e X=u (coord 0 a) (coord 0 b) (coord X.1 X.2)/2*Pair22.vectorDensity (n+1) a b c e X:=by
  unfold density5 Pair22.vectorDensity trueVector potential5 inner5
  have E (i:I):currentP (n+1) (coord 0 c) (coord 0 e) (coord X.1 X.2) i*
   (u (coord 0 a) (coord 0 b) (coord X.1 X.2)/2*potential (coord 0 a) (coord 0 b) (coord X.1 X.2) i)=
   u (coord 0 a) (coord 0 b) (coord X.1 X.2)/2*(currentP (n+1) (coord 0 c) (coord 0 e) (coord X.1 X.2) i*potential (coord 0 a) (coord 0 b) (coord X.1 X.2) i):=by ring
  simp_rw [E,←Finset.mul_sum];ring
 rw [Q,Pair22.actual_vector_sum _ _ _ _ _ hz]
 have H:(Pair22.vectorTerms (n+1)).bulks (Pair22.wN (n+1)) a b c e X=2*(terms n).bulks (low1 n) a b c e X:=by
  simp [Pair22.Combination.bulks,Pair22.vectorTerms,terms,low1,p,Fin.sum_univ_succ,Pair22.Term.bulk];ring
 rw [H,←scale_terms]
 ring

theorem actual_massive_vertex(n:ℕ){a b c e:E4}(h:separated a b c e):
 Integrable (density5 n a b c e) (halfSpace 4) ∧
 (∫X,density5 n a b c e X ∂halfSpace 4)=
 externalScale (raised (low2 n) .ab) (orderedSix h)*(terms n).shapes (low2 n) (orderedSix h).crossU (orderedSix h).crossV:=by
 let S:=orderedSix h
 have hP:3≤p n:=by unfold p pval;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
 have H2:Integrable (density (low2 n) a b c e) (halfSpace 4):=Pair33Four.lowered_L1 hP h
 have L2:=(terms n).position_sum (low2 n) h H2
 have EQ:∀ᵐ X:Point 4 ∂halfSpace 4,density5 n a b c e X=(dist a b^2)⁻¹*(terms n).bulks (low2 n) a b c e X:=Derivative.positive_height.mono (fun X hz=>massive_density n a b c e hz)
 refine ⟨(L2.1.const_mul _).congr (EQ.mono fun _ H=>H.symm),?_⟩
 rw [integral_congr_ae EQ,integral_const_mul,L2.2]
 have K:externalScale (low2 n) S/S.ab=externalScale (raised (low2 n) .ab) S:=Mixed.external_lowered (low2 n) S
 have D:S.ab=dist a b^2:=rfl
 have K':externalScale (low2 n) S/(dist a b^2)=externalScale (raised (low2 n) .ab) S:=by rw [←D,K]
 rw [show (dist a b^2)⁻¹*(externalScale (low2 n) S*(terms n).shapes (low2 n) S.crossU S.crossV)=
 (externalScale (low2 n) S/(dist a b^2))*((terms n).shapes (low2 n) S.crossU S.crossV) by ring,K']

#print axioms massive_density
#print axioms actual_massive_vertex
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector.Massive
