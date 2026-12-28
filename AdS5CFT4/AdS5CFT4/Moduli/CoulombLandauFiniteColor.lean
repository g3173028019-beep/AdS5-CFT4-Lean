import AdS5CFT4.Moduli.CoulombLandauNegativeForm
/-! Embed the selected physical W negative direction into any
finite color theory containing the separated magnetic pair as a
block, with arbitrary dynamical spectator block and no spectator
variation. The original quadratic action, not merely the field
equation of the 2×2 subsystem, has exactly the same coefficient. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombBlock
open Gauge Matrix Finset MeasureTheory
open scoped BigOperators
variable {R:Type*}[CommRing R]{N M:ℕ}

theorem block_tangent_diagonal(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(C a:Bosons N R)(D b:Bosons M R)(i j:Label):
    tangentTensor p (light e C D) (light e a b) i j=
      bd e (tangentTensor p C a i j) (tangentTensor p D b i j):=by
  unfold tangentTensor
  change coupled p (light e C D) i (bd e (a j) (b j))-coupled p (light e C D) j (bd e (a i) (b i))=_
  rw [coupled_block_diagonal,coupled_block_diagonal,blocks_sub]

theorem block_bracket_diagonal(e:Fin N⊕Fin M≃Fin (N+M))(a:Bosons N R)(b:Bosons M R)(i j:Label):
    bracket (light e a b i) (light e a b j)=bd e (bracket (a i) (a j)) (bracket (b i) (b j)):=by
  unfold light bracket
  rw [bd_bd,bd_bd,blocks_sub]

theorem block_fix_diagonal(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(C a:Bosons N R)(D b:Bosons M R):
    fixDiv p (light e C D) (light e a b)=bd e (fixDiv p C a) (fixDiv p D b):=by
  unfold fixDiv
  change (∑i, coupled p (light e C D) i (bd e (a i) (b i)))=_
  simp_rw [coupled_block_diagonal,bd_sum]

theorem actual_block_Q4(p:Chart R)(e:Fin N⊕Fin M≃Fin (N+M))(C a:Bosons N R)(D b:Bosons M R):
    Q4 p (light e C D) (light e a b)=Q4 p C a+Q4 p D b:=by
  unfold Q4
  simp_rw [literal_block_field,block_bracket_diagonal,block_tangent_diagonal,block_fix_diagonal,pair_bd,
    mul_add,Finset.sum_add_distrib]
  ring

theorem zero_Q4(p:Chart R)(D:Bosons M R):Q4 p D (fun _=>0)=0:=by
  unfold Q4 fixDiv
  simp [tangentTensor,coupled,bracket,pair]
#print axioms actual_block_Q4
end AdS5CFT4.Moduli.CoulombBlock

namespace AdS5CFT4.Moduli.LandauW
open Gauge Matrix Complex Finset MeasureTheory CoulombBlock

def pairBackground(e:Fin 1⊕Fin 1≃Fin 2)(B M:ℝ):Bosons 2 Smooth:=light e (physicalBlock B M) neutralBlock
def pairVariation(e:Fin 1⊕Fin 1≃Fin 2)(B ε:ℝ):Bosons 2 Smooth:=heavy e (rootMode B ε) (lowerMode B ε)
/-- Every finite color extension has exactly the same original
Q4 on this embedded variation, including all spectators. Hence the
already established finite-integral negative mode is unchanged. -/
theorem finite_color_Q4_eq {K:ℕ}(e:Fin 1⊕Fin 1≃Fin 2)(E:Fin 2⊕Fin K≃Fin (2+K))
    (D:Bosons K Smooth)(B M ε:ℝ):
    Q4 continuum (light E (pairBackground e B M) D) (light E (pairVariation e B ε) (fun _=>0))=
      Q4 continuum (pairBackground e B M) (pairVariation e B ε):=by
  rw [actual_block_Q4,zero_Q4,add_zero]
#print axioms finite_color_Q4_eq
end AdS5CFT4.Moduli.LandauW
