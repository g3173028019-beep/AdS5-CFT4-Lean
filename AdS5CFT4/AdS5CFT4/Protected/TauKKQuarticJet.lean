import AdS5CFT4.Protected.TauKKQuarticAngular
import AdS5CFT4.Protected.TauDiskQuartic
/-! True original IIB disk scalar kinetic contraction on the
product AdS5 × S5. The six Cartesian internal slots describe
the induced tangent gradient (one normal direction identically
zero), with its physical metric scale L^-2. The external jets
and original nonlinear local quartic follow from the same
Cayley density; metric/F5 fluctuation exchange is separate. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
open Complex Real Finset InternalTwo
open AdS5CFT4.Protected.Tau
open AdS5CFT4.Protected.Tau.Disk
open scoped Classical ComplexConjugate

def blockMetric{n:ℕ}(g:Metric n)(L:ℝ):Metric (n+6):=
 Fin.addCases (fun i=>Fin.addCases (g i) (fun _=>0))
   (fun i=>Fin.addCases (fun _=>0) (fun j=>if i=j then 1/L^2 else 0))

lemma block_symmetric{n:ℕ}(g:Metric n)(hg:∀i j,g i j=g j i)(L:ℝ):
 ∀i j,blockMetric g L i j=blockMetric g L j i:=by
 intro i j
 induction i using Fin.addCases <;> induction j using Fin.addCases <;>
   simp [blockMetric,hg,eq_comm]

lemma actual_contract_block{n:ℕ}(g:Metric n)(L:ℝ)(p q:Fin n→ℝ)(u v:Fin 6→ℝ):
 contract (blockMetric g L) (Fin.addCases p u) (Fin.addCases q v)=
 contract g p q+(1/L^2)*(∑j:Fin 6,u j*v j):=by
 unfold contract
 simp only [blockMetric,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right]
 simp only [zero_mul,mul_zero,sum_const_zero,add_zero,zero_add,ite_mul,Finset.sum_ite_eq',mem_univ,if_true]
 rw [mul_sum]
 apply congrArg (fun x:ℝ=>(∑i:Fin n,∑j:Fin n,g i j*p i*q j)+x)
 apply sum_congr rfl;intro i hi;simp [Finset.sum_ite_eq];ring

lemma real_addCases{n:ℕ}(v:Fin n→ℂ)(w:Fin 6→ℂ):
 reJet (Fin.addCases v w)=Fin.addCases (reJet v) (reJet w):=by
 funext i;induction i using Fin.addCases <;>simp [reJet]

lemma imag_addCases{n:ℕ}(v:Fin n→ℂ)(w:Fin 6→ℂ):
 imJet (Fin.addCases v w)=Fin.addCases (imJet v) (imJet w):=by
 funext i;induction i using Fin.addCases <;>simp [imJet]

lemma actual_jet_block{n:ℕ}(g:Metric n)(L:ℝ)(v:Fin n→ℂ)(w:Fin 6→ℂ):
 jetPair (blockMetric g L) (Fin.addCases v w)=
 jetPair g v+(1/L^2)*(∑i:Fin 6,normSq (w i)):=by
 unfold jetPair
 rw [real_addCases,imag_addCases,actual_contract_block,actual_contract_block]
 simp_rw [reJet,imJet,normSq_apply,sum_add_distrib]
 ring

def fullJet{n:ℕ}(k:ℕ)(s:RoundFive.S)(f:ℂ)(v:Fin n→ℂ):Fin (n+6)→ℂ:=
 Fin.addCases (fun i=>selectedGlobal k s*v i) (fun j=>f*tangentGradient k s j)

theorem actual_product_jet{n:ℕ}(g:Metric n)(L:ℝ)(k:ℕ)(s:RoundFive.S)(f:ℂ)(v:Fin n→ℂ):
 jetPair (blockMetric g L) (fullJet k s f v)=
 normSq (selectedGlobal k s)*jetPair g v+normSq f/L^2*(∑i:Axis,normSq (tangentGradient k s i)):=by
 unfold fullJet
 rw [actual_jet_block,pair_scaled]
 simp_rw [normSq_mul,←mul_sum]
 ring

theorem actual_local_quartic{n:ℕ}(g:Metric n)(hg:∀i j,g i j=g j i)(L:ℝ)(k:ℕ)
 (s:RoundFive.S)(f:ℂ)(v:Fin n→ℂ):
 quarticC (blockMetric g L) (f*selectedGlobal k s) (star (f*selectedGlobal k s))
   (fullJet k s f v) (fun i=>star (fullJet k s f v i))=
 (((-4*normSq f*((normSq (selectedGlobal k s))^2*jetPair g v+
   normSq f/L^2*(normSq (selectedGlobal k s)*
      ∑i:Axis,normSq (tangentGradient k s i)))):ℝ):ℂ):=by
 rw [physical_complex_vertex _ (block_symmetric g hg L),normSq_mul,actual_product_jet]
 push_cast
 ring

#print axioms actual_product_jet
#print axioms actual_local_quartic
end AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
