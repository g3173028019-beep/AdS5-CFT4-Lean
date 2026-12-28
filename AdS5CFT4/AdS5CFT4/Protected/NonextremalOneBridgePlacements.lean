import AdS5CFT4.Protected.NonextremalOneBridge

/-! Literal polarized trace expansion of the general one-bridge sector,
including all positions of the only X and X† insertion on the two short
cycles. This identifies the finite multiplicities with the independent
actual joint Gaussian integration rather than stipulating their values. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MeasureTheory Finset
open AdS5CFT4.Protected.FlavorWick (matFlavor)
open scoped ComplexConjugate Classical

def allShortL{N:ℕ}(r:ℕ)(w:Joint N):ℂ:=
 ∑a∈range (r+1),Matrix.trace ((matFlavor w.1 false)^a*readMatrix N w.2*(matFlavor w.1 false)^(r-a))
def allShortR{N:ℕ}(q:ℕ)(w:Joint N):ℂ:=
 ∑a∈range (q+1),Matrix.trace ((matFlavor w.1 true)^a*(readMatrix N w.2)ᴴ*(matFlavor w.1 true)^(q-a))

def allPlacements{N r q:ℕ}(w:Joint N):ℂ:=
 ∑g:Fin (r+q)→Bool,conj (longTrace g w.1)*allShortL r w*allShortR q w

lemma placement_density{N r q:ℕ}(w:Joint N):
 allPlacements (r:=r) (q:=q) w=((r:ℂ)+1)*((q:ℂ)+1)*∑g:Fin (r+q)→Bool,jointDensity g w:=by
 unfold allPlacements allShortL allShortR
 simp_rw [short_placement]
 rw [mul_sum]
 apply sum_congr rfl;intro g hg
 unfold jointDensity leftShort rightShort
 ring

theorem all_placements_L1(N r q:ℕ):Integrable (allPlacements (N:=N) (r:=r) (q:=q)) (jointLaw N):=by
 have E:=integrable_finsetSum (univ:Finset (Fin (r+q)→Bool)) (f:=fun g=>jointDensity (N:=N) g)
   (fun g _=>full_joint_L1 g)
 have H:(allPlacements (N:=N) (r:=r) (q:=q))=(fun w=>((r:ℂ)+1)*((q:ℂ)+1)*∑g:Fin (r+q)→Bool,jointDensity g w):=funext placement_density
 rw [H]
 exact E.const_mul _

theorem actual_all_placements(N r q:ℕ):
 (∫w,allPlacements (N:=N) (r:=r) (q:=q) w ∂jointLaw N)=generalizedCoefficient N r q:=by
 simp_rw [placement_density]
 rw [integral_const_mul,integral_finsetSum _ (fun g _=>full_joint_L1 g)]
 rfl

#print axioms actual_all_placements
end AdS5CFT4.Protected.OneBridge
