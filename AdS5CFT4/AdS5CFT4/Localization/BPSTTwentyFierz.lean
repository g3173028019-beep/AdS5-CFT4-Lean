import AdS5CFT4.Localization.BPSTBerezin
/-! # The selected Q₊=tr φ² and Q₋=tr φ̄² semiclassical scalar insertions
The supplied broken-SUSY scalar is bilinear in two flavors of chiral
zero modes. Square and sum the color components using the actual top
Grassmann coefficient. This is distinct from a sixteen-dilatino insertion. -/
open Matrix Complex
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.BPSTTwentyFierz
open BPSTConnection BPSTWeylSpin BPSTBerezin
def rows2 (i k:Fin 2) : M := Matrix.of ![Pi.single i (1:ℂ),Pi.single k 1]
def word (i j k l:Fin 2) : Matrix B B ℂ :=
  (Matrix.fromBlocks (rows2 i k) (0:M) 0 (rows2 j l)).submatrix
     (Equiv.swap (.inl 1) (.inr 0)) id
theorem swap_sign (i j k l:Fin 2) :
    top (word i j k l)= -(rows2 i k).det*(rows2 j l).det := by
  rw [exterior_top,word,Matrix.det_permute,Equiv.Perm.sign_swap (by decide),Matrix.det_fromBlocks_zero₂₁]
  norm_num
def square (T:M) : ℂ := ∑i:Fin 2,∑j:Fin 2,∑k:Fin 2,∑l:Fin 2,T i j*T k l*top (word i j k l)
theorem fierz (T:M) : square T= -2*T.det := by
  unfold square;simp_rw [swap_sign];simp [rows2,Fin.sum_univ_two,Matrix.det_fin_two,Pi.single_apply];ring
def epsS:M:=!![0,1;-1,0]
def bilinearSquared (z:ℝ) (q:X):ℂ:= ∑a:Fin 3,square (epsS*form z q a)
private theorem det_sig (a:Fin 3) : (sig a.castSucc).det=1 := by fin_cases a <;> norm_num [sig,Matrix.det_fin_two]
/-- Overall source convention: sum the color bilinears without the
constant color trace and the constant SUSY/operator normalization. -/
theorem local_value {z:ℝ} (h:0<z) (q:X) : bilinearSquared z q=((-384*z^4/(D z q)^4:ℝ):ℂ) := by
  unfold bilinearSquared;simp_rw [fierz,Matrix.det_mul,form_eq h,Matrix.det_smul,det_sig]
  simp [epsS,Matrix.det_fin_two] <;>push_cast <;>ring
#print axioms fierz
#print axioms local_value
end AdS5CFT4.Localization.BPSTTwentyFierz


