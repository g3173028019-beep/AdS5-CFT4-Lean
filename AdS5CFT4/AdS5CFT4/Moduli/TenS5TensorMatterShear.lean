import AdS5CFT4.Moduli.TenS5TensorMatterJet
import AdS5CFT4.Protected.IIBThreeFormHodge
/-! Retained tensor G3 source: genuine external orthonormal 5d offdiag 1,2. 1506.01385v2 Eq5.18 C2=Y_i B_i (absorbed scale), dB=−i T*B/L. Pure (3,0) contracted indices carry 1/(Δ L²) and B_eff=(TY)_i B_i, while mixed (2,1) carries Q_ij/L² and two placements. The displayed raw contraction must still be multiplied by standard IIB Einstein stress prefactor. For background constant T and fixed F5 pure ext5+int5, direct linear-in-δF5 quadratic variation has no offdiag contribution (only pure ext5 overlaps, hence proportional to g); not a full nonlinear uplift including omitted scalars. -/
noncomputable section
namespace AdS5CFT4.Moduli.TensorMatterShear
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.S5TensorMatterJet (actual_Q_coords)
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot signA)
open scoped Matrix BigOperators
abbrev Two:=Fin 10→ℝ
def pairLabel(i j:Idx):Fin 10:=match i,j with
 | 0,1=>0 | 0,2=>1 | 0,3=>2 | 0,4=>3 | 1,2=>4
 | 1,3=>5 | 1,4=>6 | 2,3=>7 | 2,4=>8 | 3,4=>9 | _,_=>0
def pairSlots(r:Fin 10):Slot:=![{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}] r
def hLabel(i j k:Idx):Fin 10:=match i,j,k with
 | 0,1,2=>9 | 0,1,3=>8 | 0,1,4=>7 | 0,2,3=>6 | 0,2,4=>5
 | 0,3,4=>4 | 1,2,3=>3 | 1,2,4=>2 | 1,3,4=>1 | 2,3,4=>0 | _,_,_=>0
def hSign(i j k:Idx):ℤ:=match i,j,k with
 | 0,1,3=>-1 | 0,2,4=>-1 | 1,2,4=>-1 | 2,3,4=>-1 | _,_,_=>1
set_option maxRecDepth 5000 in
lemma actual_pair_support : ∀i j:Idx,i<j→pairSlots (pairLabel i j)={i,j}:=by decide
set_option maxRecDepth 5000 in
lemma actual_star_support : ∀i j k:Idx,i<j→j<k→pairSlots (hLabel i j k)=({i,j,k}:Slot)ᶜ:=by decide
set_option maxRecDepth 5000 in
lemma actual_star_sign : ∀i j k:Idx,i<j→j<k→hSign i j k=signA (({i,j,k}:Slot)ᶜ):=by decide
/-- Original ordered independent two-form slots and their antisymmetric extension. -/
def B(a:Two)(i j:Idx):ℝ:=if i < j then a (pairLabel i j) else if j < i then -(a (pairLabel j i)) else 0
def hOrd(a:Two)(i j k:Idx):ℝ:=(hSign i j k:ℝ)*a (hLabel i j k)
/-- Original Hodge three-form: all six reorderings with the true Lorentzian star sign. -/
def H(a:Two)(i j k:Idx):ℝ:=
 if i=j ∨ j=k ∨ i=k then 0 else if i < j then
  if j < k then hOrd a i j k else if i < k then -hOrd a i k j else hOrd a k i j
 else if i < k then -hOrd a j i k else if j < k then hOrd a j k i else -hOrd a k j i
def sig(i:Idx):ℝ:=if i=0 then -1 else 1
def s2(a b:Two):ℝ:=∑k:Idx,sig k*B a 1 k*B b 2 k
def s3(a b:Two):ℝ:=∑k:Idx,∑l:Idx,sig k*sig l*H a 1 k l*H b 2 k l
/-- Actual offdiag component, not relying on pointwise scalar stress guess. -/
lemma actual_star_contraction(a b:Two):s3 a b=2*s2 b a:=by
 norm_num [s3,s2,H,hOrd,hLabel,hSign,B,pairLabel,sig,Fin.sum_univ_succ] <;> ring
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def rePair(R I:ι→Two)(i j:ι):ℝ:=s2 (R i) (R j)+s2 (I i) (I j)
def hPair(R I:ι→Two)(i j:ι):ℝ:=s3 (R i) (R j)+s3 (I i) (I j)
def symPair(A:ι→ι→ℝ)(i j:ι):ℝ:=(A i j+A j i)/2
lemma actual_symstar(R I:ι→Two)(i j:ι):symPair (hPair R I) i j=2*symPair (rePair R I) i j:=by
 unfold symPair hPair rePair;simp_rw [actual_star_contraction];ring
/-- Real Hermitian contraction of the complex tensor; multiplication by −i just swaps the real/imaginary slots with one sign on both tensors. Symmetrizing the real flavor pair retains the original contraction for every symmetric angular weight. -/
lemma actual_weighted_sym(K:ι→ι→ℝ)(hs:∀i j,K i j=K j i)(A:ι→ι→ℝ):
 (∑i,∑j,K i j*symPair A i j)=(∑i,∑j,K i j*A i j):=by
 have E:(∑i,∑j,K i j*A j i)=(∑i,∑j,K i j*A i j):=by
  rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [hs j i]
 calc
  _=(1/2:ℝ)*((∑i,∑j,K i j*A i j)+(∑i,∑j,K i j*A j i)):=by
    simp only [symPair,←Finset.sum_add_distrib,mul_sum];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  _=_:=by rw [E];ring
/-- Actual projected raw ten-dimensional offdiag three-form contraction at gauge-free fixed T. -/
def rawShear(L:ℝ)(T:PMat ι)(y:ι→ℝ)(R I:ι→Two):ℝ:=
 (∑i:ι,∑j:ι,((T*ᵥy) i*(T*ᵥy) j/qWarp T y*symPair (hPair R I) i j+2*tangentQ T y i j*symPair (rePair R I) i j))/L^2
theorem actual_shear_source(L:ℝ)(T:PMat ι)(y:ι→ℝ)(R I:ι→Two):
 rawShear L T y R I=(∑i:ι,∑j:ι,2*T i j*symPair (rePair R I) i j)/L^2:=by
 unfold rawShear;congr 1;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 rw [actual_symstar,actual_Q_coords];ring
#print axioms actual_star_support
#print axioms actual_star_sign
#print axioms actual_star_contraction
#print axioms actual_weighted_sym
#print axioms actual_shear_source
end AdS5CFT4.Moduli.TensorMatterShear
