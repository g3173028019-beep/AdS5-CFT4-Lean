import AdS5CFT4.Protected.GauginoBilinearWick
import AdS5CFT4.Perturbative.BargmannTransport
/-! Actual mixed boson–fermion Wick word norm for two distinct Weyl
markers in a fixed ordering. A single occurrence of each auxiliary
species is not being treated as a bosonic particle: its measured
one-particle overlap is exactly the already derived exterior CAR
pair contraction. This transport holds for arbitrary bosonic inventory
and arbitrary finite colour label, before the large-N limit. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.Marked
open AdS5CFT4.Protected Gaussian AdS5CFT4.Protected.Gaugino
open MeasureTheory Finset Complex
open scoped BigOperators ComplexConjugate Classical
variable {d:ℕ}
def mixedInventory (e:Fin d→₀ℕ)(a b:Fin d):(Fin 3×Fin d)→₀ℕ:=
 Finsupp.equivFunOnFinite.symm (fun p=>if p.1=0 then e p.2 else if p.1=1 then if p.2=a then 1 else 0 else if p.2=b then 1 else 0)
lemma inventory_read(e:Fin d→₀ℕ)(a b:Fin d)(f:Fin 3)(c:Fin d):
 mixedInventory e a b (f,c)=if f=0 then e c else if f=1 then if c=a then 1 else 0 else if c=b then 1 else 0:=rfl
lemma inventory_equal(e g:Fin d→₀ℕ)(a b c h:Fin d):
 mixedInventory e a b=mixedInventory g c h↔e=g ∧ a=c ∧ b=h:=by
 constructor
 · intro E
   refine ⟨?_,?_,?_⟩
   · ext x;have F:=congrArg (fun x':(Fin 3×Fin d)→₀ℕ=>x' (0,x)) E
     simpa [inventory_read] using F
   · have F:=congrArg (fun x':(Fin 3×Fin d)→₀ℕ=>x' (1,a)) E
     by_contra N;norm_num [inventory_read,N] at F
   · have F:=congrArg (fun x':(Fin 3×Fin d)→₀ℕ=>x' (2,b)) E
     by_contra N;norm_num [inventory_read,N] at F
 · rintro ⟨rfl,rfl,rfl⟩;rfl
lemma mixed_multiplicity(e:Fin d→₀ℕ)(a b:Fin d):
 Gaussian.multiplicity (mixedInventory e a b)=Gaussian.multiplicity e:=by
 unfold Gaussian.multiplicity
 rw [Fintype.prod_prod_type]
 simp only [inventory_read,Fin.prod_univ_three]
 norm_num
 have A(c:Fin d):(if c=a then 1 else 0:ℕ).factorial=1:=by split_ifs <;>rfl
 have B(c:Fin d):(if c=b then 1 else 0:ℕ).factorial=1:=by split_ifs <;>rfl
 simp [A,B]
/-- The genuine Fock pair with one false-spin and one true-spin marker. -/
def fermionPacket(a b:Fin d):F d:=pair (a,0,false) (b,0,true)
def fermionRead(a b:Fin d):F d→ₗ[ℂ]F d:=(remove (b,0,true)).comp (remove (a,0,false))
lemma exact_fermion_overlap(a b c h:Fin d):
 fermionRead a b (fermionPacket c h)=(kr a c*kr b h) • (1:F d):=by
 unfold fermionRead fermionPacket
 simp only [LinearMap.comp_apply,pairWick,mode_kr]
 simp [kr]
/-- Actual combined Gaussian/exterior contraction, rather than a
formal assignment of the two markers to commuting fields. -/
def mixedPair(e g:Fin d→₀ℕ)(a b c h:Fin d):F d:=
 (∫X,conj (Gaussian.wave e X)*Gaussian.wave g X ∂Gaussian.ensemble (Fin d)) •
  fermionRead a b (fermionPacket c h)
theorem mixed_measured(e g:Fin d→₀ℕ)(a b c h:Fin d):
 mixedPair e g a b c h=
 (∫X,conj (Gaussian.wave (mixedInventory e a b) X)*Gaussian.wave (mixedInventory g c h) X
   ∂Gaussian.ensemble (Fin 3×Fin d)) • (1:F d):=by
 unfold mixedPair
 rw [exact_fermion_overlap,smul_smul,Gaussian.wave_moment,Gaussian.wave_moment]
 simp only [inventory_equal,mixed_multiplicity]
 by_cases E:e=g <;>by_cases A:a=c <;>by_cases B:b=h <;>simp [E,A,B,kr]
/-- Embedding into any larger independent coordinate space (e.g. the
three diagonal colour blocks) preserves the exact mixed norm. -/
theorem mixed_embedded {β:Type*}[Fintype β](j:(Fin 3×Fin d)↪β)
 (e g:Fin d→₀ℕ)(a b c h:Fin d):
 mixedPair e g a b c h=
 (∫X,conj (Gaussian.wave ((mixedInventory e a b).embDomain j) X)*
   Gaussian.wave ((mixedInventory g c h).embDomain j) X ∂Gaussian.ensemble β) • (1:F d):=by
 rw [mixed_measured,Gaussian.wave_moment,Gaussian.wave_moment,
   AdS5CFT4.Perturbative.BargmannTransport.multiplicity_embed]
 congr 1
 have H:((mixedInventory e a b).embDomain j)=((mixedInventory g c h).embDomain j)↔mixedInventory e a b=mixedInventory g c h:=by
   constructor
   · intro E;apply Finsupp.ext;intro x
     simpa only [Finsupp.embDomain_apply_self] using congrArg (fun f:β→₀ℕ=>f (j x)) E
   · intro E;rw [E]
 by_cases E:mixedInventory e a b=mixedInventory g c h <;>simp [H,E]
end AdS5CFT4.Protected.Gaugino.Marked
#print axioms AdS5CFT4.Protected.Gaugino.Marked.mixed_measured
#print axioms AdS5CFT4.Protected.Gaugino.Marked.mixed_embedded
