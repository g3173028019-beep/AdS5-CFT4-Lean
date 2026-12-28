import AdS5CFT4.SUSY.HooftLineHardCombo
/-! Literal coupled scalar/three-vector charged angular
source. On the actual regular lowest p=1 mode f, express
K=i k f and A=a n f+b∇f, with k,a,b real. Rephase the scalar
to obtain a real matrix, derived from the physical colour
source and true angular derivatives independently. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.HooftLine
def hardLow:Matrix (Fin 3) (Fin 3) ℝ:=
 !![3/4,-1,0;-1,11/4,-1;0,-2,3/4]
def scalarSeed(k:ℝ)(u:ℝ):ℂ:=Complex.I*(k:ℂ)*(lowest u:ℂ)
def scalarSource(k a b u φ:ℝ):ℂ:=
 hardL2 1 (fun x _=>scalarSeed k x) u φ+
 rootK (n u φ) (scalarSeed k u) (comboV a b u φ) (.inl ())
def vectorMix(k a b u φ:ℝ)(i:Fin 3):ℂ:=
 rootK (n u φ) (scalarSeed k u) (comboV a b u φ) (.inr i)
def vectorSourceH(k a b u φ:ℝ)(i:Fin 3):ℂ:=
 hardL2 1 (fun x y=>comboH a b x y i) u φ+helicity (vectorMix k a b u φ) i
theorem actual_low_scalar(c:Fin 3→ℝ){u:ℝ}(h:0<u)(k:u<1)(φ:ℝ):
 scalarSource (c 0) (c 1) (c 2) u φ=scalarSeed ((hardLow*ᵥc) 0) u:=by
 unfold scalarSource scalarSeed
 rw [hardL2_const_mul,actual_lowest_L2 h k]
 change _ + (-Complex.I*dotN u φ (comboV (c 1) (c 2) u φ))=_
 rw [actual_dot_combo _ _ h k]
 simp [hardLow,Matrix.mulVec,dotProduct,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_three]
 push_cast;ring
lemma actual_vector_mix(k a b:ℝ){u:ℝ}(h:0<u)(v:u<1)(φ:ℝ)(i:Fin 3):
 vectorMix k a b u φ i= -(k:ℂ)*radVector u φ i-(b:ℂ)*gradVector u φ i:=by
 unfold vectorMix rootK
 change _-Complex.I*crossN u φ (comboV a b u φ) i=_
 rw [actual_cross_combo a b h v]
 unfold scalarSeed radVector
 ring_nf
 rw [Complex.I_sq]
 ring
lemma actual_vector_mix_H(k a b:ℝ){u:ℝ}(h:0<u)(v:u<1)(φ:ℝ)(i:Fin 3):
 helicity (vectorMix k a b u φ) i= -(k:ℂ)*radH u φ i-(b:ℂ)*gradH u φ i:=by
 fin_cases i <;>simp [helicity,actual_vector_mix k a b h v,radH,gradH] <;>ring
theorem actual_low_vector(c:Fin 3→ℝ){u:ℝ}(h:0<u)(k:u<1)(φ:ℝ)(i:Fin 3):
 vectorSourceH (c 0) (c 1) (c 2) u φ i=
 comboH ((hardLow*ᵥc) 1) ((hardLow*ᵥc) 2) u φ i:=by
 unfold vectorSourceH
 rw [actual_combo_L2 _ _ h k,actual_vector_mix_H _ _ _ h k,comboH_split]
 simp [hardLow,Matrix.mulVec,dotProduct,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_three]
 push_cast;ring
#print axioms actual_low_scalar
#print axioms actual_vector_mix
#print axioms actual_low_vector
end AdS5CFT4.SUSY.HooftLine
